```python
from pathlib import Path
import shutil, subprocess
work = Path("mc6ap6_fn7h7b7q").resolve()
assert (work / "model.py").is_file()
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
using namespace std;
constexpr int N=20;
int w[N],cnt[4],pc[4][4],pm[4][4],ok[1024][11];
unsigned B[N];
long long words,pairpass,fullpass,bycut[21],byexc[9];
FILE *out;

bool ap(const unsigned *b,int n,int cut){
    // b is in clockwise word order; the linear order starts at cut.
    int v[20],R[20];
    for(int i=0;i<n;i++) v[i]=(i+cut)%n,R[i]=1;
    for(int i=n-2;i>=0;i--){
        int L=1;
        R[i]=1;
        for(int j=i+1;j<n;j++){
            int old=L;
            if((b[v[i]]>>v[j])&1){
                L=max(L,1+R[j]); R[j]=max(R[j],1+old);
                if(L>=6) return true;
            }
        }
    }
    return false;
}

void visit(int i){
    if(i!=N){
        for(int a=0;a<4;a++) if(cnt[a]<5 && (!a || cnt[a]<cnt[a-1])){
            w[i]=a; ++cnt[a]; visit(i+1); --cnt[a];
        }
        return;
    }
    ++words;
    memset(pc,0,sizeof(pc)); memset(pm,0,sizeof(pm)); memset(B,0,sizeof(B));
    for(int j=0;j<N;j++){
        for(int a=0;a<4;a++)if(a!=w[j]){
            int lo=min(a,w[j]),hi=max(a,w[j]);
            pm[lo][hi]|=(w[j]==hi)<<pc[lo][hi]++;
        }
        for(int h=0;h<j;h++) if(w[h]>=w[j]){
            B[h]|=1u<<j; B[j]|=1u<<h;
        }
    }
    int exc=0;
    for(auto b:B) exc+=max(0,__builtin_popcount(b)-7);
    if(exc>8)return;
    memset(pc,0,sizeof(pc));
    unsigned mask=0;
    for(int cut=0;cut<=N;cut++){
        bool valid=true;
        for(int a=0;a<4 && valid;a++)for(int b=a+1;b<4;b++)
            if(!ok[pm[a][b]][pc[a][b]]){valid=false;break;}
        if(valid){
            ++pairpass;
            if(!ap(B,N,cut)){
                ++fullpass; ++bycut[cut]; ++byexc[exc]; mask|=1u<<cut;
            }
        }
        if(cut<N)for(int a=0;a<4;a++)if(a!=w[cut])++pc[min(a,w[cut])][max(a,w[cut])];
    }
    if(mask){
        uint64_t word=0;
        for(int j=0;j<N;j++)word|=uint64_t(w[j])<<(2*j);
        fprintf(out,"%llu %u %d\n",(unsigned long long)word,mask,exc);
    }
}
int main(int argc,char**argv){
    for(int p=0;p<1024;p++)if(__builtin_popcount((unsigned)p)==5){
        unsigned b[10]={};
        for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)if(((p>>i)&1)>=((p>>j)&1)){
            b[i]|=1u<<j; b[j]|=1u<<i;
        }
        for(int c=0;c<=10;c++)ok[p][c]=!ap(b,10,c);
    }
    out=fopen(argv[1],"w");if(!out)return 1;
    visit(0);fclose(out);
    printf("ballot words %lld; pair-filter surviving cuts %lld; full-DP surviving cuts %lld\n",
           words,pairpass,fullpass);
    printf("by cut:");for(auto x:bycut)printf(" %lld",x);
    printf("\nby forced degree excess:");for(auto x:byexc)printf(" %lld",x);puts("");
}
'''
(work/"words.cpp").write_text(cpp)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3",str(work/"words.cpp"),"-o",str(work/"words")],check=True)
subprocess.run([str(work/"words"),str(work/"words.txt")],check=True)
print("distinct surviving anchor rank words",sum(1 for _ in (work/"words.txt").open()))
```
