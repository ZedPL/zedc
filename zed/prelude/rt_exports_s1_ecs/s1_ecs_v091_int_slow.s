/* Stage Z17 checked x86-64 integer slow-path routines embedded in s1_ecs_v091_elf_glue.zed (Q505).
 * Matches repaired rt_export_elf_glue.zed: traps with stderr message and exit code 134 on
 * 64-bit signed overflow, shift overflow/negative shift, division/modulo by zero, and
 * INT64_MIN / -1 (instead of wrapping, returning 0, or raising SIGFPE signal 8).
 */
    .text

    .globl s1_int_add_slow
    .type s1_int_add_slow, @function
s1_int_add_slow:
    movq %rdi, %rax
    addq %rsi, %rax
    jo .Ltrap_ovf
    ret
    .size s1_int_add_slow, .-s1_int_add_slow

    .globl s1_int_sub_slow
    .type s1_int_sub_slow, @function
s1_int_sub_slow:
    movq %rdi, %rax
    subq %rsi, %rax
    jo .Ltrap_ovf
    ret
    .size s1_int_sub_slow, .-s1_int_sub_slow

    .globl s1_int_neg_slow
    .type s1_int_neg_slow, @function
s1_int_neg_slow:
    movq %rdi, %rax
    negq %rax
    jo .Ltrap_ovf
    ret
    .size s1_int_neg_slow, .-s1_int_neg_slow

    .globl s1_int_mul_slow
    .type s1_int_mul_slow, @function
s1_int_mul_slow:
    movq %rdi, %rax
    imulq %rsi, %rax
    jo .Ltrap_ovf
    ret
    .size s1_int_mul_slow, .-s1_int_mul_slow

    .globl s1_int_div_slow
    .type s1_int_div_slow, @function
s1_int_div_slow:
    testq %rsi, %rsi
    jz .Ltrap_div0
    movabsq $-9223372036854775808, %rax
    cmpq %rax, %rdi
    jne .Ldiv_go
    cmpq $-1, %rsi
    je .Ltrap_ovf
.Ldiv_go:
    movq %rdi, %rax
    cqto
    idivq %rsi
    ret
    .size s1_int_div_slow, .-s1_int_div_slow

    .globl s1_int_mod_slow
    .type s1_int_mod_slow, @function
s1_int_mod_slow:
    testq %rsi, %rsi
    jz .Ltrap_div0
    movabsq $-9223372036854775808, %rax
    cmpq %rax, %rdi
    jne .Lmod_go
    cmpq $-1, %rsi
    jne .Lmod_go
    xorl %eax, %eax
    ret
.Lmod_go:
    movq %rdi, %rax
    cqto
    idivq %rsi
    movq %rdx, %rax
    ret
    .size s1_int_mod_slow, .-s1_int_mod_slow

    .globl s1_int_shl
    .type s1_int_shl, @function
s1_int_shl:
    testq %rsi, %rsi
    js .Ltrap_ovf
    testq %rdi, %rdi
    jz .Lshl_zero
    cmpq $63, %rsi
    jg .Ltrap_ovf
    movl %esi, %ecx
    movq %rdi, %rax
    salq %cl, %rax
    movq %rax, %rdx
    sarq %cl, %rdx
    cmpq %rdi, %rdx
    jne .Ltrap_ovf
    ret
.Lshl_zero:
    xorl %eax, %eax
    ret
    .size s1_int_shl, .-s1_int_shl

.Ltrap_ovf:
    leaq .Lmsg_ovf(%rip), %rsi
    movl $38, %edx
    jmp .Ltrap_die

.Ltrap_div0:
    leaq .Lmsg_div0(%rip), %rsi
    movl $29, %edx

.Ltrap_die:
    movl $2, %edi
    movl $1, %eax
    syscall
    movl $134, %edi
    movl $231, %eax
    syscall
    ud2

.Lmsg_ovf:
    .ascii "zed runtime error: integer overflow\n\0\0"
.Lmsg_div0:
    .ascii "zed runtime error: div by 0\n\0"
