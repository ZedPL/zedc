#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
