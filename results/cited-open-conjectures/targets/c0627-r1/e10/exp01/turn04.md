```python
from itertools import permutations, combinations
from math import comb
from pathlib import Path
import subprocess, tempfile, shutil

# D = S \ {d}. Test P + 2F + 4K in divided counts, with P subset D,
# F empty or a singleton in V, K subset U intersect D. For each D and
# each U intersect D, compute ALL successful singleton cells together.
perms=[(0,)+s+(4,) for s in permutations((1,2,3))]
group=[[1<<(5*b[j]+a[i] if tr else 5*a[i]+b[j])
        for i in range(5) for j in range(5)]
       for a in perms for b in perms for tr in (0,1)]
seen=set()
reps=[]
for holes in combinations(range(25),7):
    m=sum(1<<j for j in holes)
    if m in seen: continue
    orbit={sum(T[j] for j in holes) for T in group}
    seen.update(orbit)
    reps.append((((1<<25)-1)^m,len(orbit)))
assert len(seen)==comb(25,7)
src=r'''
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
using W=uint64_t;
using I=uint32_t;
int pc(I x){return __builtin_popcount(x);}
int main(){
 int A[]={0,6,5,3,7},g[25],back[64],mult;
 fill(back,back+64,-1);
 W enc[25]={},zmask=0;
 for(int j=0;j<6;j++)zmask|=1ull<<(5*j);
 for(int i=0;i<25;i++){
  back[g[i]=A[i/5]+8*A[i%5]]=i;
  for(int j=0;j<6;j++)if(g[i]>>j&1)enc[i]|=1ull<<(5*j);
 }
 W C[26][26]={},bad[17]={},tot[17]={},worst[17]={};
 for(int i=0;i<26;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=(i?C[i-1][j-1]+C[i-1][j]:0);}
 const I all=(1u<<25)-1, empty=1u<<25;
 I D; vector<I> ok(1<<18);
 while(scanf("%u%d",&D,&mult)==2){
  int ix[18],n=0;for(int i=0;i<25;i++)if(D>>i&1)ix[n++]=i;
  W Z[2][512]={};
  unsigned char X[2][512]={},wt[512]={};
  for(int j=1;j<512;j++){
   wt[j]=pc(j);
   for(int a=0;a<2;a++){
    int i=ix[9*a+__builtin_ctz(j)];
    Z[a][j]=Z[a][j&(j-1)]+enc[i];
    X[a][j]=X[a][j&(j-1)]^g[i];
   }
  }
  I opts[19][64]={};
  for(int h=0;h<512;h++)for(int l=0;l<512;l++){
   int w=wt[h]+wt[l];if(w&1)continue;
   W z=Z[0][l]+Z[1][h];if(z&zmask)continue;
   int sig=0,c=0;
   for(int j=0;j<6;j++){
    sig|=((z>>(5*j+1))&1)<<j;
    c|=((z>>(5*j+2))&1)<<j;
   }
   if((w&3)==0){
    if(!sig)opts[(48-w)/4][c]|=empty;
   }else if(back[sig]>=0){
    // sum P = 2*sig + 4*c coordinatewise mod 8.
    // Adding twice the singleton produces divided carry c XOR sig.
    opts[(46-w)/4][c^sig]|=1u<<back[sig];
   }
  }
  for(int h=0;h<512;h++)for(int l=0;l<512;l++)
   ok[h*512+l]=opts[wt[h]+wt[l]][X[1][h]^X[0][l]];
  for(int s=1;s<(1<<18);s*=2)
   for(int i=0;i<(1<<18);i+=2*s)for(int j=0;j<s;j++)ok[i+j+s]|=ok[i+j];
  W loc[17]={};
  for(int h=0;h<512;h++)for(int l=0;l<512;l++){
   I f=ok[512*h+l];if(f&empty)continue;
   int a=wt[h]+wt[l],n0=18-pc(D&f),e=7-pc((all^D)&f);
   if(a>=7&&a<=16){int v=33-2*a;
    loc[a]+=e*C[n0][v-1]; // d outside U must belong to V
   }
   if(a>=6&&a<=15){int t=a+1,v=33-2*t;
    loc[t]+=7*C[n0][v]+e*C[n0][v-1]; // d in U
   }
  }
  for(int t=7;t<=16;t++){
   int v=33-2*t;
   bad[t]+=loc[t]*mult;
   worst[t]=max(worst[t],loc[t]);
   tot[t]+=7ull*mult*(C[18][t]*C[18][v-1]+C[18][t-1]*C[19][v]);
  }
 }
 for(int t=7;t<=16;t++)printf("%d %llu %llu %llu\n",t,(unsigned long long)tot[t],(unsigned long long)bad[t],(unsigned long long)worst[t]);
}
'''
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/'a.cpp'; e=Path(d)/'a'
    f.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(f),"-o",str(e)],check=True)
    s=subprocess.check_output([str(e)],input="".join(f"{m} {n}\n" for m,n in reps),text=True)
    print("t | positive-loss (S,B,d) | not certified by empty/singleton F | largest per D")
    print(s,end="")
    for line in s.splitlines():
        t,n,b,w=map(int,line.split());v=33-2*t
        assert n==comb(25,19)*19*(comb(18,t)*comb(18,v-1)+comb(18,t-1)*comb(19,v))
```
