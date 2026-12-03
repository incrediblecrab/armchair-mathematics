```python
from itertools import permutations, combinations
from math import comb
from pathlib import Path
import tempfile, subprocess, shutil

# X=4*1_F+8*1_K fits even after *any* loss, for F<=V, K<=U,
# including F and K overlapping. First use only K inside U intersection V.
p=[(0,)+s+(4,) for s in permutations((1,2,3))]
group=[[1<<(5*b[j]+a[i] if tr else 5*a[i]+b[j])
        for i in range(5) for j in range(5)]
       for a in p for b in p for tr in (0,1)]
full=(1<<25)-1
def representatives(v):
    seen=set()
    for holes in combinations(range(25),25-v):
        m=sum(1<<i for i in holes)
        if m not in seen:
            orbit={sum(T[i] for i in holes) for T in group}
            seen.update(orbit)
            yield full^m,len(orbit)
    assert len(seen)==comb(25,v)

src=r'''
#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
using W=uint64_t;
int pc(unsigned i){return __builtin_popcount(i);}
int main(){
 unsigned M; int mult,t,v,ex=0;
 W good[20]={},bad[20]={}, allclosed=0, nV=0;
 int A[5]={0,6,5,3,7};
 W parity=0; for(int j=0;j<6;j++)parity|=1ull<<(5*j);
 while(scanf("%u%d%d%d",&M,&mult,&t,&v)==4){
  int g[20],n=0; W enc[20]={};
  for(int i=0;i<25;i++)if(M>>i&1){
   g[n]=A[i/5]+8*A[i%5];
   for(int j=0;j<6;j++)if(g[n]>>j&1)enc[n]|=1ull<<(5*j);
   n++;
  }
  int N=1<<n, L=n/2, Ls=1<<L;
  W sl[1024]={},sr[1024]={};
  unsigned char xl[1024]={},xr[1024]={};
  for(int i=1;i<Ls;i++){int j=__builtin_ctz(i);sl[i]=sl[i&(i-1)]+enc[j];xl[i]=xl[i&(i-1)]^g[j];}
  for(int i=1;i<N/Ls;i++){int j=L+__builtin_ctz(i);sr[i]=sr[i&(i-1)]+enc[j];xr[i]=xr[i&(i-1)]^g[j];}
  W carry[13]={};
  for(int h=0;h<N/Ls;h++)for(int l=0;l<Ls;l++){
   W z=sr[h]+sl[l];if(z&parity)continue;
   int w=pc(h)+pc(l);if((w&1)||w>24)continue;
   int k=(24-w)/2;if(k>t||carry[k]==~W(0))continue;
   int c=0;for(int j=0;j<6;j++)c|=((z>>(5*j+1))&1)<<j;
   carry[k]|=1ull<<c;
  }
  vector<W> ok(N/64);
  for(int h=0;h<N/Ls;h++)for(int l=0;l<Ls;l++){
   int k=pc(h)+pc(l);
   if(k<=t && ((carry[k]>>(xl[l]^xr[h]))&1)){
    int m=h*Ls+l;ok[m>>6]|=1ull<<(m&63);
   }
  }
  W masks[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,
             0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
  for(W &x:ok)for(int j=0;j<6;j++)x|=(x&masks[j])<<(1<<j);
  for(int step=1;step<N/64;step*=2)
   for(int i=0;i<N/64;i+=2*step)for(int j=0;j<step;j++)ok[i+j+step]|=ok[i+j];
  bool closed=true;
  for(int i=0;i<N;i++){int a=pc(i);if(a<t-(19-v)||a>t)continue;
   if((ok[i>>6]>>(i&63))&1)good[a]+=mult;
   else {bad[a]+=mult;closed=false;
    if(!ex){printf("first unresolved (V mask, compact U intersection V mask): %u %d\n",M,i);ex=1;}
   }
  }
  if(closed)allclosed+=mult;
  nV+=mult;
 }
 printf("V all closed %llu / %llu\n",(unsigned long long)allclosed,(unsigned long long)nV);
 for(int i=0;i<20;i++)if(good[i]||bad[i])printf("layer %d %llu %llu\n",i,(unsigned long long)good[i],(unsigned long long)bad[i]);
}
'''
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/'q.cpp'; exe=Path(d)/'q'
    f.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(f),"-o",str(exe)],check=True)
    for t in (7,8):
        v=33-2*t
        reps=list(representatives(v))
        assert sum(n for _,n in reps)==comb(25,v)
        text="".join(f"{m} {n} {t} {v}\n" for m,n in reps)
        out=subprocess.check_output([str(exe)],input=text,text=True)
        print("t",t,"|V|",v,"representatives",len(reps),flush=True)
        print(out,end="")
        covered=total=0
        for line in out.splitlines():
            if line.startswith("layer"):
                a,g,b=map(int,line.split()[1:])
                assert g+b==comb(25,v)*comb(v,a)
                outside=t-a
                ways=comb(25-v,outside)*comb(25-v-outside,19-v-outside)
                covered+=g*ways
                total+=(g+b)*ways
        assert total==comb(25,19)*comb(19,v)*comb(19,t)
        print("labeled (S,B) certified at every loss",covered,"of",total,
              "unresolved",total-covered,flush=True)
```
