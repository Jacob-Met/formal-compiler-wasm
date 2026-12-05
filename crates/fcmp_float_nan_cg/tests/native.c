#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t (*leaf)(const uint64_t *,uint64_t *,unsigned char *,uint64_t,uint64_t *);
#define DECL(i) extern uint32_t fcmp_fn_##i(const uint64_t *,uint64_t *,unsigned char *,uint64_t,uint64_t *);
DECL(0) DECL(1) DECL(2) DECL(3) DECL(4) DECL(5) DECL(6) DECL(7)
DECL(8) DECL(9) DECL(10) DECL(11) DECL(12) DECL(13) DECL(14) DECL(15)
#define F(i) fcmp_fn_##i
static leaf funcs[]={F(0),F(1),F(2),F(3),F(4),F(5),F(6),F(7),F(8),F(9),F(10),F(11),F(12),F(13),F(14),F(15)};
static uint64_t digest(const unsigned char *p,size_t n){
    uint64_t h=UINT64_C(14695981039346656037);while(n--)h=(h^*p++)*UINT64_C(1099511628211);return h;
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    FILE *in=fopen(argv[1],"rb");if(!in)return 3;
    uint64_t r[6],canary=0xbad00bad91ee7dabULL,n=0;
    unsigned char memory[65536]={0};for(size_t i=0;i<257;i++)memory[i]=(unsigned char)(i*29);
    const uint64_t before=digest(memory,sizeof(memory));
    for(;;){
        size_t got=fread(r,1,sizeof(r),in);if(!got)break;if(got!=sizeof(r)||r[0]>=16)return 4;
        uint64_t val=canary,left=r[2];
        uint32_t status=funcs[r[0]](&r[1],&val,memory,sizeof(memory),&left);
        if(status!=r[3] || left!=r[5] || val!=(status?canary:r[4])){
            fprintf(stderr,"row %llu op %llu input %llx: status=%u value=%llx fuel=%llu\n",
                    (unsigned long long)n,(unsigned long long)r[0],(unsigned long long)r[1],status,(unsigned long long)val,(unsigned long long)left);return 5;
        }
        n++;
    }
    if(ferror(in)||!n||before!=digest(memory,sizeof(memory)))return 6;
    printf("%llu x64 executions; FNV %016llx\n",(unsigned long long)n,(unsigned long long)before);
    return fclose(in);
}
