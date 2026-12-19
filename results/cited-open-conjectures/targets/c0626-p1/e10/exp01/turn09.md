```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Every 7 or 8 distinct singletons in one quotient fiber impose a test
# independent of that fiber's offset: translating all of them changes
# neither a triple sum nor a six-sum. Normalize their total to zero.
# For seven points each six-sum is -x; for eight it is -(x+y).
# Thus the core's 9-layer bounds individual points or every pair sum,
# respectively. Its 12-layer bounds every triple sum in both cases.
src = r'''
#include <array>
#include <cstdint>
#include <cstdio>
#include <algorithm>
using namespace std;
constexpr int Q=729, L=(Q+63)/64;
struct Bits { uint64_t w[L]{}; };
static int ad[Q][Q], negv[Q], chosen[8], sample[8], goal;
static Bits pairOK[Q], tripleOK[Q];
static unsigned long long nodes,hits,leaves;
static bool complete;
static inline bool has(const Bits& b,int x) {return (b.w[x/64]>>(x%64))&1;}
static inline void put(Bits& b,int x) {b.w[x/64]|=1ULL<<(x%64);}
static inline void intersect(Bits& a,const Bits& b){
    for(int k=0;k<L;k++) a.w[k]&=b.w[k];
}
static inline int pop(Bits& a){
    for(int k=0;k<L;k++) if(a.w[k]){
        int j=__builtin_ctzll(a.w[k]);a.w[k]&=a.w[k]-1;return 64*k+j;
    }
    return -1;
}
static void search(Bits avail,int n,int sum){
    if(++nodes>35000000){complete=false;return;}
    if(n==goal-2){
        ++leaves;
        int x;
        while((x=pop(avail))>=0){
            int y=negv[ad[sum][x]];
            if(y<=x || !has(avail,y) || !has(pairOK[x],y))continue;
            bool ok=true;
            for(int j=0;j<n;j++)
                if(!has(tripleOK[ad[x][chosen[j]]],y)){ok=false;break;}
            if(ok){
                chosen[n]=x;chosen[n+1]=y;
                if(!hits)copy(chosen,chosen+goal,sample);
                ++hits;
            }
        }
        return;
    }
    int x;
    while(complete && (x=pop(avail))>=0){
        Bits next=avail;
        intersect(next,pairOK[x]);
        for(int j=0;j<n;j++)intersect(next,tripleOK[ad[x][chosen[j]]]);
        int left=0;
        for(auto t:next.w)left+=__builtin_popcountll(t);
        if(left<goal-1-n)continue;
        chosen[n]=x;search(next,n+1,ad[sum][x]);
    }
}
int main(){
    for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
        int a=x,b=y,s=0;
        for(int p=1;p<Q;p*=3){s+=((a%3+b%3)%3)*p;a/=3;b/=3;}
        ad[x][y]=s;
    }
    for(int x=0;x<Q;x++)negv[x]=ad[x][x];
    int extra;
    while(scanf("%d",&extra)==1){
        int h9[Q],h12[Q];
        for(auto &x:h9)if(scanf("%d",&x)!=1)return 2;
        for(auto &x:h12)if(scanf("%d",&x)!=1)return 2;
        for(goal=8;goal>=7;goal--){
            Bits start;
            for(int x=0;x<Q;x++){
                if(goal==8 || h9[x])put(start,x);
                pairOK[x]=Bits{};tripleOK[x]=Bits{};
                for(int y=0;y<Q;y++){
                    int s=ad[x][y];
                    if(goal==7 || h9[s])put(pairOK[x],y);
                    if(s && h12[negv[s]])put(tripleOK[x],y);
                }
            }
            nodes=hits=leaves=0;complete=true;
            search(start,0,0);
            printf("extra=%d size=%d exhaustive=%d nodes=%llu forced-pair-nodes=%llu normalized-sets=%llu",
                   extra,goal,int(complete),nodes,leaves,hits);
            if(hits){printf(" first=");for(int j=0;j<goal;j++)printf("%d,",sample[j]);}
            puts("");fflush(stdout);
        }
    }
}
'''
d=6
pw=3**np.arange(d)
V=(np.arange(729)[:,None]//pw%3).astype(np.int16)
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
sz=occ.sum(1)
inputs=[]
for e in (0,4,13,41,80,121,368):
    U=V[list(tuple(pw)+(0,e))]
    s=(occ@U%3)@pw
    h=(np.bincount(sz*729+s,minlength=17*729).reshape(17,729)==0)
    inputs.append(" ".join(map(str,[e,*h[9].astype(int),*h[12].astype(int)])))
# Independent indexed and direct checks on every printed example.
cc=shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp"; exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    proc=subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write("\n".join(inputs)+"\n")
    proc.stdin.close()
    zero={}
    for line in proc.stdout:
        print(line.rstrip(),flush=True)
        a=dict(z.split("=",1) for z in line.split())
        e,k=int(a["extra"]),int(a["size"])
        if a["exhaustive"]=="1" and int(a["normalized-sets"])==0:
            zero[e]=min(k,zero.get(e,9))
        if "first" in a:
            X=[int(x) for x in a["first"].strip(",").split(",")]
            assert len(set(X))==k and not np.any(V[X].sum(0)%3)
            U=V[list(tuple(pw)+(0,e))]
            s=(occ@U%3)@pw
            for j in (3,6):
                core_counts=np.bincount(s[sz==15-j],weights=2**(occ[sz==15-j]==1).sum(1),
                                        minlength=729).astype(np.int64)
                target=((-V[np.array(list(it.combinations(X,j)))].sum(1))%3)@pw
                assert core_counts[target].sum()==0
                if j==3: assert np.all(target!=0)
    assert proc.wait()==0
profiles=[(a,b,14-a-b) for a in range(15) for b in range(15-a)
          if b<=14-a-b and (b+2*(14-a-b))%3==0]
print("profiles excluded by a single oversized fiber:",
      {e:sum(max(m)>=k for m in profiles) for e,k in zero.items()})
```
