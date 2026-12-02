/*
 * ============================================================================
 *  filemgr.c —— 文件资源管理程序
 *  操作系统课程报告
 *
 *  一个表驱动的命令行文件管理器，在 Linux 下使用 POSIX 系统调用实现：
 *      目录：创建 / 删除 / 重命名
 *      文件：复制 / 删除 / 重命名 / 显示内容 / 写入内容
 *
 *  设计要点：
 *    1) 解析层与执行层解耦 —— 命令表 + 函数指针分发，新增命令只需加一行表项；
 *    2) 全部使用系统调用，不调用 system() / exec 家族转调 cp、rm、mv；
 *    3) 所有用户输入按不可信处理，做长度、类型、参数个数三重校验。
 *
 *  编译： gcc -std=c11 -O2 -Wall -Wextra -o fm filemgr.c
 *  运行： ./fm mkdir -p demo/a          （一次性模式）
 *         ./fm                          （交互模式）
 * ============================================================================
 */

#define _GNU_SOURCE

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

/* ---------------------------------------------------------------------------
 * 1. 常量与全局状态
 * ------------------------------------------------------------------------ */

#define MAX_TOKENS    64      /* 一条命令最多切分出多少个 token          */
#define MAX_TOKEN_LEN 4096    /* 单个 token 的最大字节数（与 PATH_MAX 同量级） */
#define COPY_BUFSZ    8192    /* 复制 / 显示时使用的缓冲区大小           */
#define MAX_DEPTH     64      /* 递归删除的最大目录深度，防御异常结构    */

/* 选项位掩码：解析结果用位或的形式携带，避免为每个命令定义一个结构体 */
#define FLAG_P (1u << 0)      /* -p 递归创建父目录   */
#define FLAG_R (1u << 1)      /* -r 递归删除         */
#define FLAG_A (1u << 2)      /* -a 追加写入         */
#define FLAG_N (1u << 3)      /* -n 显示行号         */
#define FLAG_F (1u << 4)      /* -f 强制覆盖         */

/* 处理函数的三种返回码 */
#define RC_OK    0            /* 执行成功            */
#define RC_FAIL (-1)          /* 执行失败            */
#define RC_EXIT (-2)          /* 请求退出交互模式    */

/* 当前正在执行的命令名，仅用于统一错误信息的输出格式 */
static const char *g_cmd = "";

/* tokenize() 的输出区。使用静态区而非 malloc，
 * 因为 token 只在当前命令的生命周期内有效，无需跨命令保留。 */
static char g_tok_area[MAX_TOKENS][MAX_TOKEN_LEN];

/* ---------------------------------------------------------------------------
 * 2. 命令表的数据结构
 * ------------------------------------------------------------------------ */

/* 一条命令的完整描述，是命令表的基本单元 */
typedef struct {
    const char *name;      /* 主命令名，如 "mkdir"                    */
    const char *alias;     /* 别名，如 "md"；无别名为 NULL            */
    int  min_args;         /* 位置参数最少个数                        */
    int  max_args;         /* 位置参数最多个数，-1 表示不限            */
    const char *allowed;   /* 允许的选项字母集合，如 "p"；空串表示无   */
    int (*fn)(int argc, char **argv, unsigned flags);  /* 处理函数指针 */
    const char *usage;     /* 用法串，help 直接输出                    */
    const char *desc;      /* 一句话说明                              */
} Command;

/* 前置声明：命令表在文件后部定义，do_help 又要访问表，用原型打破循环依赖 */
static const Command g_cmds[];
static const Command *lookup(const char *name);
static int do_help(int argc, char **argv, unsigned flags);

/* ---------------------------------------------------------------------------
 * 3. 错误处理与工具函数
 * ------------------------------------------------------------------------ */

/*
 * 统一错误出口。所有错误都从这一个函数走，保证输出格式一致：
 *     fm: mkdir: a/b: No such file or directory
 * 这样测试时一眼就能看出是哪条命令、哪个参数出的问题。
 * 命令尚未确定（如词法分析阶段）时省略命令名，避免出现 "fm: error:"。
 */
static void errf(const char *fmt, ...)
{
    va_list ap;

    fputs("fm: ", stderr);
    if (*g_cmd)
        fprintf(stderr, "%s: ", g_cmd);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
}

/* 系统调用失败时调用，把 errno 翻译成人能读懂的原因 */
static void errsys(const char *what)
{
    errf("%s: %s", what, strerror(errno));
}

/* 拼接 "dir/name"，自动补斜杠，并做长度检查 */
static int join_path(char *out, size_t cap, const char *dir, const char *name)
{
    size_t dl = strlen(dir);
    size_t nl = strlen(name);
    int    need_slash = (dl > 0 && dir[dl - 1] != '/');

    if (dl + nl + (size_t)need_slash + 1 > cap)
        return -1;

    memcpy(out, dir, dl);
    if (need_slash)
        out[dl++] = '/';
    memcpy(out + dl, name, nl + 1);
    return 0;
}

/* 取路径中的文件名部分。先复制到静态区再处理，避免修改调用者的字符串；
 * 同时忽略尾部斜杠（"a/b/" 的 basename 是 "b" 而不是空串）。 */
static const char *path_base(const char *path)
{
    static char buf[PATH_MAX];
    size_t n = strlen(path);
    const char *p;

    while (n > 1 && path[n - 1] == '/')
        n--;
    if (n >= sizeof buf)
        n = sizeof buf - 1;
    memcpy(buf, path, n);
    buf[n] = '\0';

    p = strrchr(buf, '/');
    return p ? p + 1 : buf;
}

/* 完整写满 len 字节：处理短写与 EINTR，是可靠 I/O 的基础 */
static int write_all(int fd, const void *buf, size_t len)
{
    const char *p = (const char *)buf;
    size_t off = 0;

    while (off < len) {
        ssize_t n = write(fd, p + off, len - off);
        if (n < 0) {
            if (errno == EINTR)
                continue;           /* 被信号打断，重试 */
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

/* ---------------------------------------------------------------------------
 * 4. 解析层：词法切分 / 命令查找 / 选项扫描
 * ------------------------------------------------------------------------ */

/* 选项字母 → 位掩码 */
static unsigned flag_bit(char c)
{
    switch (c) {
    case 'p': return FLAG_P;
    case 'r': return FLAG_R;
    case 'a': return FLAG_A;
    case 'n': return FLAG_N;
    case 'f': return FLAG_F;
    default:  return 0;
    }
}

/*
 * 把一行输入切分成 token 数组。
 *
 * 相比 strtok()，这里额外支持引号与转义，因为
 *     fm write a.txt "hello world"
 * 这类内容本身含空格的场景，用 strtok 会被拆成两个参数。
 *
 * 规则：
 *   - 空格、制表符为分隔符，连续分隔符合并；
 *   - 双引号内的空格不作为分隔符，引号本身不进入结果；
 *   - 反斜杠转义其后一个字符（支持 \" 与 \\）；
 *   - 引号未闭合视为语法错误；
 *   - token 数量或单个 token 长度超限时报错，而不是静默截断
 *     （截断会悄悄改动路径，比直接报错危险得多）。
 *
 * 返回 token 个数；语法错误返回 -1。
 */
static int tokenize(const char *line, char **out, int max)
{
    int n = 0;
    const char *r = line;

    for (;;) {
        char *w;
        size_t len = 0;
        int quoted = 0;

        while (*r == ' ' || *r == '\t')
            r++;
        if (*r == '\0')
            break;

        if (n >= max) {
            errf("参数过多，最多支持 %d 个", max);
            return -1;
        }

        w = g_tok_area[n];

        while (*r && (quoted || (*r != ' ' && *r != '\t'))) {
            if (*r == '\\' && r[1]) {           /* 转义序列 */
                if (len + 1 >= MAX_TOKEN_LEN)
                    goto too_long;
                w[len++] = r[1];
                r += 2;
                continue;
            }
            if (*r == '"') {                    /* 引号只是状态切换，不写入结果 */
                quoted = !quoted;
                r++;
                continue;
            }
            if (len + 1 >= MAX_TOKEN_LEN)
                goto too_long;
            w[len++] = *r++;
        }

        if (quoted) {
            errf("语法错误：引号未闭合");
            return -1;
        }

        w[len] = '\0';
        out[n++] = w;
        continue;

too_long:
        errf("单个参数过长，上限 %d 字节", MAX_TOKEN_LEN - 1);
        return -1;
    }

    out[n] = NULL;
    return n;
}

/* 按名字或别名查找命令表；未命中返回 NULL */
static const Command *lookup(const char *name)
{
    const Command *c;

    for (c = g_cmds; c->name; c++) {
        if (strcmp(name, c->name) == 0)
            return c;
        if (c->alias && strcmp(name, c->alias) == 0)
            return c;
    }
    return NULL;
}

/*
 * 扫描选项，把位置参数收集到 pargv 里。
 *
 * 不使用 getopt 的原因：getopt 会重排 argv，而 write 命令要求内容参数
 * 保持原始顺序；且题目考察重点正是"自己解析命令行"。
 *
 * 规则：
 *   - "-abc" 视为 -a -b -c 合并写法，逐字符解析；
 *   - 选项在命令允许的字母集合内才接受，否则立即报错（不静默忽略）；
 *   - 单独的 "--" 表示选项结束，其后的参数即使以 '-' 开头也按位置参数处理。
 *
 * 返回 0 成功，-1 失败。
 */
static int scan_options(int argc, char **argv, const char *allowed,
                        unsigned *flags, int *pargc, char **pargv)
{
    int i;
    int n = 0;
    int end_of_opts = 0;
    unsigned f = 0;

    for (i = 0; i < argc; i++) {
        char *a = argv[i];

        if (!end_of_opts && strcmp(a, "--") == 0) {
            end_of_opts = 1;
            continue;
        }
        if (!end_of_opts && a[0] == '-' && a[1] != '\0') {
            char *c;
            for (c = a + 1; *c; c++) {
                if (!allowed || !strchr(allowed, *c)) {
                    errf("未知选项 -%c（可用选项: %s）",
                         *c, (allowed && *allowed) ? allowed : "无");
                    return -1;
                }
                f |= flag_bit(*c);
            }
            continue;
        }
        pargv[n++] = a;
    }

    *flags = f;
    *pargc = n;
    return 0;
}

/* ---------------------------------------------------------------------------
 * 5. 执行层（一）：目录操作
 * ------------------------------------------------------------------------ */

/* 递归创建目录，等价于 mkdir -p：逐级尝试，已存在不算错误 */
static int mkdir_p(const char *path)
{
    char buf[PATH_MAX];
    char *p;

    if (strlen(path) >= sizeof buf) {
        errf("%s: 路径过长", path);
        return RC_FAIL;
    }
    snprintf(buf, sizeof buf, "%s", path);

    /* 从第 2 个字符开始扫描，跳过开头的 '/'（绝对路径的情况） */
    for (p = buf + 1; *p; p++) {
        if (*p != '/')
            continue;
        *p = '\0';
        if (mkdir(buf, 0755) != 0 && errno != EEXIST) {
            errsys(buf);
            return RC_FAIL;
        }
        *p = '/';
    }
    if (mkdir(buf, 0755) != 0 && errno != EEXIST) {
        errsys(buf);
        return RC_FAIL;
    }
    return RC_OK;
}

/*
 * 递归删除目录树。核心算法：
 *   先用 lstat 判断类型（不跟随符号链接，避免顺着链接删到目录外），
 *   是目录就遍历子项递归删除，子项清空后再 rmdir 自己；
 *   不是目录就 unlink（符号链接删的是链接本身，不动其目标）。
 * depth 用于限制递归深度，防止异常深的结构把调用栈打穿。
 */
static int remove_tree(const char *path, int depth)
{
    struct stat st;
    DIR *dir;
    struct dirent *ent;
    char child[PATH_MAX];
    int rc = RC_OK;

    if (depth > MAX_DEPTH) {
        errf("%s: 目录层级超过 %d，已中止", path, MAX_DEPTH);
        return RC_FAIL;
    }

    if (lstat(path, &st) != 0) {
        errsys(path);
        return RC_FAIL;
    }

    if (!S_ISDIR(st.st_mode)) {
        if (unlink(path) != 0) {
            errsys(path);
            return RC_FAIL;
        }
        return RC_OK;
    }

    dir = opendir(path);
    if (!dir) {
        errsys(path);
        return RC_FAIL;
    }

    while ((ent = readdir(dir)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0)
            continue;
        if (join_path(child, sizeof child, path, ent->d_name) != 0) {
            errf("%s: 子路径过长，跳过", ent->d_name);
            rc = RC_FAIL;
            continue;
        }
        if (remove_tree(child, depth + 1) != 0)
            rc = RC_FAIL;       /* 单个子项失败不中断整体，继续清理其余部分 */
    }
    closedir(dir);

    if (rc == RC_OK && rmdir(path) != 0) {
        errsys(path);
        rc = RC_FAIL;
    }
    return rc;
}

/* mkdir <dir> [-p] */
static int do_mkdir(int argc, char **argv, unsigned flags)
{
    (void)argc;

    if (flags & FLAG_P)
        return mkdir_p(argv[0]);

    if (mkdir(argv[0], 0755) != 0) {
        errsys(argv[0]);
        return RC_FAIL;
    }
    return RC_OK;
}

/* rmdir <dir> [-r] */
static int do_rmdir(int argc, char **argv, unsigned flags)
{
    (void)argc;

    if (flags & FLAG_R)
        return remove_tree(argv[0], 0);

    if (rmdir(argv[0]) != 0) {
        errsys(argv[0]);        /* 非空目录会得到 "Directory not empty" */
        return RC_FAIL;
    }
    return RC_OK;
}

/* ---------------------------------------------------------------------------
 * 6. 执行层（二）：文件操作
 * ------------------------------------------------------------------------ */

/*
 * rm <file>
 * 只删普通文件和符号链接；遇到目录明确拒绝，提示改用 rmdir。
 * 这是有意的设计——避免一条 rm 命令把整个目录树删掉。
 */
static int do_rm(int argc, char **argv, unsigned flags)
{
    struct stat st;

    (void)argc;
    (void)flags;

    if (lstat(argv[0], &st) != 0) {
        errsys(argv[0]);
        return RC_FAIL;
    }
    if (S_ISDIR(st.st_mode)) {
        errf("%s: 是目录，请使用 rmdir", argv[0]);
        return RC_FAIL;
    }
    if (unlink(argv[0]) != 0) {
        errsys(argv[0]);
        return RC_FAIL;
    }
    return RC_OK;
}

/*
 * rename <old> <new>
 * 文件与目录共用同一个系统调用 rename(2)——这正是 Linux 中 mv 的行为，
 * 因此不需要为两者各写一套实现，只在错误提示里区分对象类型。
 */
static int do_rename(int argc, char **argv, unsigned flags)
{
    struct stat st;
    const char *src = argv[0];
    const char *dst = argv[1];

    (void)argc;
    (void)flags;

    if (lstat(src, &st) != 0) {
        errsys(src);
        return RC_FAIL;
    }
    if (rename(src, dst) != 0) {
        if (errno == EXDEV)
            errf("%s -> %s: 跨文件系统重命名，请先 cp 再 rm", src, dst);
        else
            errsys(dst);
        return RC_FAIL;
    }
    return RC_OK;
}

/*
 * cp [-f] <src> <dst>
 * 需要处理的边界比想象中多，逐条对应下面的代码：
 *   1. 源必须是普通文件（本程序不支持复制目录）；
 *   2. 目标是已存在的目录时，自动拼成 目标/源文件名；
 *   3. 源与目标是同一个文件（dev+ino 相同）时拒绝，否则 O_TRUNC 会先清空源；
 *   4. 目标已存在需加 -f 才覆盖，防止误操作；
 *   5. 循环读写，处理 EINTR 与短写；
 *   6. 中途失败则删除半成品，不留下残缺文件。
 */
static int do_cp(int argc, char **argv, unsigned flags)
{
    const char *src = argv[0];
    const char *dst = argv[1];
    const char *final = dst;
    char target[PATH_MAX];
    char buf[COPY_BUFSZ];
    struct stat sst, tst;
    int in = -1, out = -1;
    int rc = RC_FAIL;
    ssize_t nr;

    (void)argc;

    /* 用 stat 跟随符号链接，与 cp 的默认行为一致 */
    if (stat(src, &sst) != 0) {
        errsys(src);
        return RC_FAIL;
    }
    if (S_ISDIR(sst.st_mode)) {
        errf("%s: 是目录，本程序仅支持复制文件", src);
        return RC_FAIL;
    }
    if (!S_ISREG(sst.st_mode)) {
        errf("%s: 不是普通文件", src);
        return RC_FAIL;
    }

    /* 目标是目录：落到目录内部，文件名沿用源文件名 */
    if (stat(dst, &tst) == 0 && S_ISDIR(tst.st_mode)) {
        if (join_path(target, sizeof target, dst, path_base(src)) != 0) {
            errf("%s: 目标路径过长", dst);
            return RC_FAIL;
        }
        final = target;
    }

    /* 目标是否存在？存在则做自我覆盖检测与 -f 检查 */
    if (stat(final, &tst) == 0) {
        if (tst.st_dev == sst.st_dev && tst.st_ino == sst.st_ino) {
            errf("%s 与 %s 指向同一个文件，拒绝覆盖", src, final);
            return RC_FAIL;
        }
        if (!(flags & FLAG_F)) {
            errf("%s 已存在，如需覆盖请加 -f", final);
            return RC_FAIL;
        }
    }

    in = open(src, O_RDONLY);
    if (in < 0) {
        errsys(src);
        return RC_FAIL;
    }

    /* 用源文件权限位创建目标；umask 可能会削掉一些位，随后 fchmod 补回 */
    out = open(final, O_WRONLY | O_CREAT | O_TRUNC, sst.st_mode & 0777);
    if (out < 0) {
        errsys(final);
        close(in);
        return RC_FAIL;
    }
    (void)fchmod(out, sst.st_mode & 0777);

    while ((nr = read(in, buf, sizeof buf)) > 0) {
        if (write_all(out, buf, (size_t)nr) != 0) {
            errsys(final);
            goto done;
        }
    }
    if (nr < 0) {
        if (errno == EINTR)
            nr = 0;             /* 读被信号打断，按已复制部分收尾 */
        else {
            errsys(src);
            goto done;
        }
    }
    rc = RC_OK;

done:
    if (close(out) != 0 && rc == RC_OK) {
        errsys(final);
        rc = RC_FAIL;
    }
    close(in);
    if (rc != RC_OK)
        unlink(final);          /* 回滚半成品 */
    return rc;
}

/*
 * cat [-n] <file>
 * 默认按缓冲区整块输出；带 -n 时逐字符扫描，遇换行递增行号，
 * 行号右对齐到 6 位，保证多行内容对齐美观。
 */
static int do_cat(int argc, char **argv, unsigned flags)
{
    const char *path = argv[0];
    struct stat st;
    char buf[COPY_BUFSZ];
    ssize_t nr;
    int fd;

    (void)argc;

    if (stat(path, &st) != 0) {
        errsys(path);
        return RC_FAIL;
    }
    if (S_ISDIR(st.st_mode)) {
        errf("%s: 是目录", path);
        return RC_FAIL;
    }

    fd = open(path, O_RDONLY);
    if (fd < 0) {
        errsys(path);
        return RC_FAIL;
    }

    if (flags & FLAG_N) {
        long lineno = 1;
        int at_line_start = 1;
        ssize_t i;

        while ((nr = read(fd, buf, sizeof buf)) > 0) {
            for (i = 0; i < nr; i++) {
                if (at_line_start) {
                    printf("%6ld\t", lineno++);
                    at_line_start = 0;
                }
                putchar((unsigned char)buf[i]);
                if (buf[i] == '\n')
                    at_line_start = 1;
            }
        }
    } else {
        while ((nr = read(fd, buf, sizeof buf)) > 0) {
            if (write_all(STDOUT_FILENO, buf, (size_t)nr) != 0)
                break;
        }
    }

    close(fd);
    fflush(stdout);

    if (nr < 0 && errno != EINTR) {
        errsys(path);
        return RC_FAIL;
    }
    return RC_OK;
}

/*
 * write [-a] <file> <content...>
 *   - 内容由多个 token 组成时用单个空格拼接，恢复用户原本的写法；
 *   - 默认 O_TRUNC 覆盖，-a 改为 O_APPEND 追加；
 *   - 文件不存在则创建，权限 0644；
 *   - 写完后补一个换行，行为与 shell 的 echo 一致，便于逐次追加观察。
 */
static int do_write(int argc, char **argv, unsigned flags)
{
    const char *path = argv[0];
    struct stat st;
    int fd, i;

    if (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) {
        errf("%s: 是目录，不能写入", path);
        return RC_FAIL;
    }

    fd = open(path, O_WRONLY | O_CREAT | ((flags & FLAG_A) ? O_APPEND : O_TRUNC), 0644);
    if (fd < 0) {
        errsys(path);
        return RC_FAIL;
    }

    for (i = 1; i < argc; i++) {
        if (i > 1 && write_all(fd, " ", 1) != 0)
            goto io_error;
        if (write_all(fd, argv[i], strlen(argv[i])) != 0)
            goto io_error;
    }
    if (write_all(fd, "\n", 1) != 0)
        goto io_error;

    if (close(fd) != 0) {
        errsys(path);
        return RC_FAIL;
    }
    return RC_OK;

io_error:
    errsys(path);
    close(fd);
    return RC_FAIL;
}

/* ---------------------------------------------------------------------------
 * 7. 辅助命令与命令表
 * ------------------------------------------------------------------------ */

/* qsort 的比较函数：按名字字典序排列 */
static int cmp_name(const void *a, const void *b)
{
    return strcmp(*(char *const *)a, *(char *const *)b);
}

/*
 * ls [dir] —— 题目未要求，但测试时需要它直观展示操作结果。
 * readdir() 返回的顺序取决于文件系统的哈希结构，不稳定，
 * 因此先把名字收集起来排序再输出，保证每次运行结果一致，
 * 报告里的截图才有可比性。
 */
static int do_ls(int argc, char **argv, unsigned flags)
{
    const char *path = (argc > 0) ? argv[0] : ".";
    DIR *dir;
    struct dirent *ent;
    char full[PATH_MAX];
    char **names = NULL;
    size_t n = 0, cap = 0, i;

    (void)flags;

    dir = opendir(path);
    if (!dir) {
        errsys(path);
        return RC_FAIL;
    }

    while ((ent = readdir(dir)) != NULL) {
        char **grown;

        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0)
            continue;
        if (n == cap) {
            cap = cap ? cap * 2 : 16;
            grown = realloc(names, cap * sizeof *names);
            if (!grown) {
                errf("内存不足");
                break;
            }
            names = grown;
        }
        names[n] = strdup(ent->d_name);
        if (!names[n]) {
            errf("内存不足");
            break;
        }
        n++;
    }
    closedir(dir);

    if (n > 1)
        qsort(names, n, sizeof *names, cmp_name);

    for (i = 0; i < n; i++) {
        struct stat st;
        char type = '?';
        long size = 0;

        if (join_path(full, sizeof full, path, names[i]) == 0 && lstat(full, &st) == 0) {
            if (S_ISDIR(st.st_mode))       type = 'd';
            else if (S_ISLNK(st.st_mode))  type = 'l';
            else                          type = '-';
            size = (long)st.st_size;
        }
        printf("%c %8ld  %s\n", type, size, names[i]);
        free(names[i]);
    }
    free(names);

    printf("—— 共 %zu 项 ——\n", n);
    return RC_OK;
}

/* exit / quit —— 仅在交互模式下有意义，返回 RC_EXIT 让主循环跳出 */
static int do_exit(int argc, char **argv, unsigned flags)
{
    (void)argc;
    (void)argv;
    (void)flags;
    return RC_EXIT;
}

/*
 * 命令表 —— 整个程序的核心数据结构。
 * 新增一条命令只需在下面加一行：解析、选项校验、参数个数校验、
 * help 输出全部自动获得支持，不需要改动分发逻辑。
 * 注意最后一项必须是 name 为 NULL 的哨兵项。
 */
static const Command g_cmds[] = {
    { "mkdir", "md",   1,  1, "p",  do_mkdir,
      "mkdir [-p] <dir>",              "创建文件夹，-p 递归创建父目录" },
    { "rmdir", "rd",   1,  1, "r",  do_rmdir,
      "rmdir [-r] <dir>",              "删除文件夹，-r 递归删除非空目录" },
    { "rm",    "del",  1,  1, "",   do_rm,
      "rm <file>",                     "删除文件（不含目录）" },
    { "rename","mv",   2,  2, "",   do_rename,
      "rename <old> <new>",            "重命名文件或文件夹" },
    { "cp",    "copy", 2,  2, "f",  do_cp,
      "cp [-f] <src> <dst>",           "复制文件，-f 覆盖已存在的目标" },
    { "cat",   "show", 1,  1, "n",  do_cat,
      "cat [-n] <file>",               "显示文件内容，-n 显示行号" },
    { "write", "w",    2, -1, "a",  do_write,
      "write [-a] <file> <content...>","写入文件内容，-a 追加（默认覆盖）" },
    { "ls",    NULL,   0,  1, "",   do_ls,
      "ls [dir]",                      "列出目录内容（辅助命令）" },
    { "help",  NULL,   0,  1, "",   do_help,
      "help [cmd]",                    "显示帮助信息" },
    { "exit",  "quit", 0,  0, "",   do_exit,
      "exit",                          "退出交互模式" },
    { NULL, NULL, 0, 0, NULL, NULL, NULL, NULL }
};

/* 打印单条命令的用法 */
static void print_usage(const Command *c)
{
    printf("用法: %s\n说明: %s\n", c->usage, c->desc);
}

/* help [cmd] */
static int do_help(int argc, char **argv, unsigned flags)
{
    const Command *c;

    (void)flags;

    if (argc > 0) {
        c = lookup(argv[0]);
        if (!c) {
            errf("没有名为 '%s' 的命令", argv[0]);
            return RC_FAIL;
        }
        print_usage(c);
        return RC_OK;
    }

    printf("fm —— 文件资源管理程序\n\n"
           "用法: fm <命令> [选项] <参数...>   一次性执行，返回码 0 成功 / 1 失败\n"
           "      fm                          不带参数进入交互模式\n\n"
           "命令一览:\n");
    for (c = g_cmds; c->name; c++)
        printf("  %-34s %s\n", c->usage, c->desc);
    printf("\n选项可合并书写（如 -pr）；'--' 表示选项结束。\n");
    return RC_OK;
}

/* ---------------------------------------------------------------------------
 * 8. 分发与入口
 * ------------------------------------------------------------------------ */

/*
 * 分发一条已经切分好的命令，依次完成四件事：
 *   查表 → 处理 --help → 扫描选项 → 校验参数个数 → 调用处理函数
 * 参数个数校验放在这一层统一做，处理函数内部不再重复判断，
 * 职责更单一，也避免每个函数各写一套报错信息。
 */
static int dispatch(int argc, char **argv)
{
    const Command *c;
    static char *pargv[MAX_TOKENS];
    unsigned flags = 0;
    int pargc = 0;
    int i;

    if (argc == 0)
        return RC_OK;                       /* 空行，什么也不做 */

    /* pargv 是定长数组，先挡住参数爆炸的情况，避免写越界 */
    if (argc - 1 > MAX_TOKENS) {
        errf("参数过多，最多支持 %d 个", MAX_TOKENS);
        return RC_FAIL;
    }

    /* 全局帮助：fm -h / fm --help */
    if (strcmp(argv[0], "-h") == 0 || strcmp(argv[0], "--help") == 0) {
        g_cmd = "help";
        return do_help(argc - 1, argv + 1, 0);
    }

    c = lookup(argv[0]);
    if (!c) {
        errf("未知命令 '%s'，输入 help 查看可用命令", argv[0]);
        return RC_FAIL;
    }
    g_cmd = c->name;                        /* 后续错误信息带上命令名 */

    /* 子命令级帮助：fm mkdir --help */
    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--help") == 0) {
            print_usage(c);
            return RC_OK;
        }
    }

    if (scan_options(argc - 1, argv + 1, c->allowed, &flags, &pargc, pargv) != 0)
        return RC_FAIL;

    if (pargc < c->min_args || (c->max_args >= 0 && pargc > c->max_args)) {
        errf("参数个数不对，用法: %s", c->usage);
        return RC_FAIL;
    }

    return c->fn(pargc, pargv, flags);
}

/* 交互模式主循环：逐行读取 → 切分 → 分发，直到 exit/quit 或 EOF */
static void repl(void)
{
    char *line = NULL;
    size_t cap = 0;
    char *toks[MAX_TOKENS];

    for (;;) {
        ssize_t n;
        int nt;

        fputs("fm> ", stdout);
        fflush(stdout);

        n = getline(&line, &cap, stdin);
        if (n < 0) {                        /* Ctrl-D */
            putchar('\n');
            break;
        }
        if (n > 0 && line[n - 1] == '\n')
            line[n - 1] = '\0';

        g_cmd = "";
        nt = tokenize(line, toks, MAX_TOKENS);
        if (nt < 0 || nt == 0)
            continue;

        if (dispatch(nt, toks) == RC_EXIT)
            break;
    }
    free(line);
}

int main(int argc, char **argv)
{
    int rc;

    /* 有参数：一次性执行一条命令，退出码供脚本与测试判断成败 */
    if (argc > 1) {
        rc = dispatch(argc - 1, argv + 1);
        return (rc == RC_OK || rc == RC_EXIT) ? 0 : 1;
    }

    /* 无参数：进入交互模式 */
    repl();
    return 0;
}
