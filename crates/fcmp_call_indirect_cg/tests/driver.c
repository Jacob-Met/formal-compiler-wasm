#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint32_t (*adapter)(unsigned char *);
struct entry {adapter target; uint32_t signature; uint32_t pad;};
extern uint32_t dispatch(struct entry *, uint32_t, uint32_t, unsigned char *);
static uint32_t increment(unsigned char *frame) {
    uint32_t value;
    memcpy(&value,frame,4);
    value++;
    memcpy(frame,&value,4);
    return 0;
}
int main(void) {
    uint32_t index,length,seed,signature;
    while (scanf("%u %u %u %u",&index,&length,&seed,&signature)==4) {
        struct entry table[4]={{increment,signature,0},{0,signature+1,0},{increment,signature^(1u<<24),0},{increment,signature,0}};
        unsigned char memory[65536]={0};
        memcpy(memory,&seed,4);
        uint32_t status=dispatch(table,length,index,memory);
        uint64_t hash=14695981039346656037ull;
        for (unsigned i=0;i<sizeof memory;i++) hash=(hash^memory[i])*1099511628211ull;
        memcpy(&seed,memory,4);
        printf("%u %u %llu\n",status,seed,(unsigned long long)hash);
    }
}
