.text
.global _start
_start:
 mrs x9,cpacr_el1
 orr x9,x9,#0x300000
 msr cpacr_el1,x9
 isb
 adrp x19,records
 add x19,x19,:lo12:records
 adrp x20,records_end
 add x20,x20,:lo12:records_end
 adrp x21,functions
 add x21,x21,:lo12:functions
next_row:
 cmp x19,x20
 b.eq check_mem
 ldp x9,x0,[x19]
 ldr x15,[x21,x9,lsl #3]
 ldr x16,[x19,#16]
 blr x15
 ldp x10,x11,[x19,#24]
 ldr x12,[x19,#40]
 cmp x10,#5
 b.ne compare
 mov x10,#3
compare:
 cmp x1,x10
 b.ne failed
 cmp x16,x12
 b.ne failed
 cbnz x1,advance
 cmp x0,x11
 b.ne failed
advance:
 add x19,x19,#48
 b next_row
check_mem:
 adrp x9,guard
 add x9,x9,:lo12:guard
 ldr x10,fnv_offset
 ldr x11,fnv_prime
 mov x12,#65536
hash:
 ldrb w13,[x9],#1
 eor x10,x10,x13
 mul x10,x10,x11
 subs x12,x12,#1
 b.ne hash
 ldr x11,fnv_expected
 cmp x10,x11
 b.ne failed
 adr x1,ok_text
 b report
failed:
 adr x1,bad_text
report:
 mov x0,#4
 hlt #0xf000
 b .
ok_text:.asciz "FCMP_A64_PASS\n"
bad_text:.asciz "FCMP_A64_FAIL_CONVERSION\n"
.balign 8
fnv_offset:.quad 14695981039346656037
fnv_prime:.quad 1099511628211
