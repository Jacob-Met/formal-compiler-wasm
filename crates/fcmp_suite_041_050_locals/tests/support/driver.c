#include <inttypes.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
typedef uint32_t lanes __attribute__((vector_size(16)));
uint8_t linear_memory[65536];
uint64_t fuel,transfers[4];
static jmp_buf jump;
_Noreturn void fixture_trap(int kind) { longjmp(jump,kind); }
uint32_t arguments[174][4];
extern uint32_t stub_1(void);
int main(void) {
    unsigned count;
    while(scanf("%"SCNu64" %u",&fuel,&count)==2) {
        if(count>174)return 2;
        for(unsigned i=0;i<count;++i)for(unsigned j=0;j<4;++j)
            if(scanf("%"SCNu32,&arguments[i][j])!=1)return 2;
        int trap=setjmp(jump);
        uint32_t result=0;
        if(!trap) result=stub_1();
        uint64_t hash=UINT64_C(14695981039346656037);
        for (size_t i=0;i<sizeof linear_memory;i++) hash=(hash^linear_memory[i])*UINT64_C(1099511628211);
        printf("%d %"PRIu32" %"PRIu64" %"PRIu64,trap,result,fuel,hash);
        for(unsigned k=0;k<4;k++)printf(" %"PRIu64,transfers[k]);
        putchar('\n');
    }
    return ferror(stdin) ? 1 : 0;
}
