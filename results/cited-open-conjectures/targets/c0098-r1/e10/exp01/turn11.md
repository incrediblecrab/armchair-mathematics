```python
from collections import Counter
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# The only cases left by turn 10 all have k=7. Enumerate their actual
# planar profiles, with a single affine orbit of the axis for all sections.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
constexpr int p=37,k=7,N=p*(p-1);
int iv[p],y[N],A[k],sel[p],height[p],lim;
M bit[p+1],base,ax[N],single[N];
unsigned char slope[N][N];
vector<int> pool;
map<M,int> cost;
unordered_set<M> seen;

void visit(int from,int n,M B,M U){
    for(int q=from;q<(int)pool.size();++q){
        int id=pool[q],h=y[id],f=height[h];
        if(f>=k)continue;
        M C=B|single[id];
        if(__builtin_popcountll(C)>lim)continue;
        int line[p]={};
        bool valid=true;
        for(int j=0;j<n;++j){
            int s=slope[sel[j]][id];
            if(s==p)continue;
            C|=bit[s];
            if(__builtin_popcountll(C)>lim ||
               1+(++line[s])+int((ax[id]>>s)&1)>k){
                valid=false;break;
            }
        }
        if(!valid)continue;
        M V=U+(M(1)<<(6*f));
        int d=__builtin_popcountll(C);
        auto it=cost.emplace(V,d);
        if(!it.second)it.first->second=min(it.first->second,d);
        ++height[h];sel[n]=id;
        visit(q+1,n+1,C,V);
        --height[h];
    }
}
void axis(){
    base=0;
    for(int x:A)base|=bit[x];
    if(seen.count(base))return;
    for(int a:A)for(int b:A)if(a!=b){
        int c=iv[(p+b-a)%p];M m=0;
        for(int x:A)m|=bit[(p+x-a)*c%p];
        seen.insert(m);
    }
    pool.clear();cost.clear();
    cost[1]=k;height[1]=1;sel[0]=0;
    for(int id=1;id<N;++id){
        M s=0;
        for(int x:A)s|=bit[(p+x-id%p)*iv[y[id]]%p];
        ax[id]=s;single[id]=s|bit[slope[0][id]];
        if(__builtin_popcountll(base|single[id])<=lim)pool.push_back(id);
    }
    visit(0,1,base,1);
    for(int a:A)printf("%d ",a);
    printf("|");
    for(auto [u,d]:cost)printf(" %llu:%d",(unsigned long long)u,d);
    puts("");
}
void enumerate(int i,int lo){
    if(i==k){axis();return;}
    for(int a=lo;a<=p-k+i;++a){A[i]=a;enumerate(i+1,a+1);}
}
int main(int argc,char **argv){
    lim=atoi(argv[1]);
    for(int i=1;i<p;++i)for(int j=1;j<p;++j)if(i*j%p==1)iv[i]=j;
    for(int i=0;i<p;++i)bit[i]=M(1)<<i;
    for(int i=0;i<N;++i)y[i]=i/p+1;
    for(int i=0;i<N;++i)for(int j=0;j<N;++j)
        slope[i][j]=(y[i]==y[j]?p:(p+j%p-i%p)*iv[(p+y[i]-y[j])%p]%p);
    if(argc==2){A[0]=0;A[1]=1;enumerate(2,2);}
    else while(scanf("%d",A)==1){
        for(int j=1;j<k;++j)if(scanf("%d",A+j)!=1)return 2;
        axis();
    }
}
"""
@cache
def decode(u):
    return () if not u else (u&63,)+decode(u>>6)

def read(exe,cut,axes=None):
    cmd=[exe,str(cut)]+([] if axes is None else ["restricted"])
    inp="" if axes is None else "".join(" ".join(map(str,A))+"\n" for A in axes)
    out=subprocess.check_output(cmd,input=inp,text=True,timeout=140)
    result={}
    for line in out.splitlines():
        a,s=line.split("|")
        row=tuple((decode(int(u)),int(d)) for u,d in (w.split(":") for w in s.split()))
        result[tuple(map(int,a.split()))]=row
    return result

@cache
def parts(n,f,hi=36):
    if not n:return ((),)
    if not f:return ()
    return tuple((a,)+t for a in range((n+f-1)//f,min(n,hi)+1)
                 for t in parts(n-a,f-1,a))

qs=[q for q in range(1,37) if 36%q==0]
@cache
def ratios(a,b):
    return min(q*((a+q-1)//q+(b+q-1)//q-1) for q in qs)

@cache
def test(D,row,cut):
    E=36-sum(D)
    O=[]
    for d in D:
        f=min(7,d-6)
        c=min(29-d,E+f,6 if d==7 else 36)
        candidates=([u for u,b in row if b<=d and sum(u)<=c] if d<=cut
                    else [u for n in range(1,c+1) for u in parts(n,f)])
        O.append(sorted((u for u in candidates if sum(a-1 for a in u)<=E),
                        key=lambda u:(-sum(u),u)))
    total=sum(max(map(sum,us),default=0) for us in O)
    if not all(O) or total<30:return 0,total
    for u in O[0]:
        for v in O[1]:
            if sum(u)+sum(v)-7>36-D[0]-D[1]:continue
            for w in O[2]:
                U=(u,v,w)
                if sum(map(sum,U))!=30:continue
                if any(sum(U[i])+sum(w)-7>36-D[i]-D[2] for i in (0,1)):continue
                L=[0]*13
                for i,j,z in ((0,1,2),(0,2,1),(1,2,0)):
                    for s,a in enumerate(U[i]):
                        for t,b in enumerate(U[j]):
                            h=s+t+1
                            L[h-1]=max(L[h-1],ratios(a,b)-(D[z]>=h))
                for j in range(11,-1,-1):L[j]=max(L[j],L[j+1])
                if sum(L)<=E:return 2,total
    return 1,total

ds=[(7,8,8),(7,8,9),(7,8,10),(7,9,9),(8,8,8),(8,8,9)]
with TemporaryDirectory() as td:
    exe=str(Path(td)/"seven")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17",
                    "-O3","-mpopcnt","-","-o",exe],input=src,text=True,check=True)
    data=read(exe,9)
    from math import comb
    orbit_count=0
    for A in data:
        St=set(A)
        stab=sum({(x*c+t)%37 for x in A}==St for t in A for b in A if b!=t
                 for c in [(b-t)%37])
        assert stab and 1332%stab==0
        orbit_count+=1332//stab
    assert orbit_count==comb(37,7)
    print("k=7 affine axis orbits",len(data),"orbit-size sum",orbit_count)
    for d in (7,8,9):
        hist=Counter(max(sum(u) for u,cost in row if cost<=d) for row in data.values())
        print("d",d,"capacity histogram",sorted(hist.items()))
    live={D:list(data) for D in ds}
    for cut in (7,8,9,10):
        if cut==10:
            need={A for D,aa in live.items() if 10 in D for A in aa}
            if need:data.update(read(exe,10,sorted(need)))
        for D in list(live):
            if cut not in D:continue
            results=[(A,test(D,tuple((u,b) for u,b in data[A] if b<=cut),cut))
                     for A in live[D]]
            hist=Counter(stage for _,(stage,_) in results)
            print("D",D,"cut",cut,"max supply",max(t for _,(_,t) in results),
                  "need 30; axes [total fail, joint fail, survive]",
                  [hist[i] for i in range(3)])
            keep=[A for A,(stage,_) in results if stage==2]
            if keep:live[D]=keep
            else:del live[D]
    print("remaining budgets and orbit counts",{D:len(aa) for D,aa in live.items()})
```
