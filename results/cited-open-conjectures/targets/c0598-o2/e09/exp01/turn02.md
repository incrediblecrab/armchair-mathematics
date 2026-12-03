```python
from pathlib import Path
import subprocess, sys
w = Path("exit24-yhqu6d3s")
assert (w/"exitlib.py").is_file()
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <numeric>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
#define EACH(j,s) for(U b##j=(s);b##j;b##j&=b##j-1) for(int j=ix(b##j), once##j=1;once##j;once##j=0)
extern "C" int extensions(int n,const U*A,int d,U*out){
    U F=(1u<<n)-1, high=F>>6, usable=F;
    vector<uint64_t> ok(high+1,~uint64_t(0));
    uint64_t bit[6];
    for(int i=0;i<6;i++){bit[i]=0;for(int j=0;j<64;j++)if(j&(1<<i))bit[i]|=uint64_t(1)<<j;}
    auto forbid=[&](U T,U p){
        uint64_t m=~uint64_t(0);
        EACH(j,T&63) m&=(p&(1u<<j))?bit[j]:~bit[j];
        U free=high&~(T>>6), h=p>>6;
        for(U a=free;;a=(a-1)&free){ok[a|h]&=~m;if(!a)break;}
    };
    for(int i=0;i<n;i++)if(pc(A[i])>=d)usable^=1u<<i;
    for(U t=31;t<=F;){
        U T=t, lo=t&-t, v=t+lo; t=v+(((v^t)/lo)>>2);
        U ends=0;bool bad=false;
        EACH(i,T){
            int k=pc(A[i]&T);if(k>2){bad=true;break;}
            if(k<2)ends|=1u<<i;
        }
        if(bad||!ends)continue;
        U reached=0,front=ends&-ends;
        while(front){reached|=front;U nx=0;EACH(i,front)nx|=A[i];front=nx&T&~reached;}
        if(reached==T){EACH(i,ends)forbid(T,1u<<i);continue;}
        U rem=T^reached, e2=ends&rem;
        if(!e2)continue;
        U r=0;front=e2&-e2;
        while(front){r|=front;U nx=0;EACH(i,front)nx|=A[i];front=nx&rem&~r;}
        if(r!=rem)continue;
        EACH(i,ends&reached)EACH(j,e2)forbid(T,(1u<<i)|(1u<<j));
    }
    int k=0;
    for(U x=usable;;x=(x-1)&usable){
        if(pc(x)<=d&&(ok[x>>6]&(uint64_t(1)<<(x&63))))out[k++]=x;
        if(!x)break;
    }
    return k;
}
extern "C" int resist(int n,const U*A,U region){
    U N[26],S[26][26],B[26][26],T[26][26],F=(1u<<n)-1;
    for(int i=0;i<n;i++)N[i]=A[i]|(1u<<i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(S[i][j]=region&~(N[i]|N[j])))return 0;
    while(true){
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            U z=S[i][j],a=z;EACH(k,z)a|=N[k];B[i][j]=B[j][i]=a;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            U z=F;EACH(k,N[i])z&=B[k][j];T[i][j]=z;
        }
        bool change=false;
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            U z=S[i][j];EACH(k,N[j])z&=T[i][k];
            if(!z)return 0;
            change|=z!=S[i][j];S[j][i]=S[i][j]=z;
        }
        if(!change)return 1;
    }
}
using Cells=vector<U>;
void canonrec(int n,const U*A,Cells c,vector<U>&best){
    for(size_t p=0;p<c.size();p++){
        U spl=c[p]; bool changed=false;Cells nc;
        for(U s:c){
            if(!(s&(s-1))){nc.push_back(s);continue;}
            U buckets[26]={};EACH(i,s)buckets[pc(A[i]&spl)]|=1u<<i;
            int k=0;for(U b:buckets)if(b){nc.push_back(b);k++;}changed|=k>1;
        }
        if(changed){c.swap(nc);p=size_t(-1);}
    }
    int choice=-1;
    for(int j=0;j<n && j<(int)c.size();j++)if(pc(c[j])>1&&(choice<0||pc(c[j])<pc(c[choice])))choice=j;
    if(choice<0){
        vector<U> val(n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[ix(c[i])]&c[j])val[i]|=1u<<j;
        if(best.empty()||val<best)best.swap(val);return;
    }
    U tried=0,s=c[choice];
    EACH(i,s){
        bool twin=false;EACH(j,tried)if(!((A[i]^A[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}
        if(twin)continue;
        U b=1u<<i;tried|=b;Cells next=c;next[choice]=b;next.insert(next.begin()+choice+1,s^b);
        canonrec(n,A,next,best);
    }
}
extern "C" void canon(int n,const U*A,U*out){
    vector<U> v;canonrec(n,A,Cells{(1u<<n)-1},v);copy(v.begin(),v.end(),out);
}
'''
(w/"kernel.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(w/"kernel.cpp"),"-o",str(w/"kernel.so")], check=True)
py = r'''
from exitlib import *
from pathlib import Path
import ctypes as ct,pickle,random
home=Path(__file__).resolve().parent
lib=ct.CDLL(str(home/"kernel.so")); W=ct.c_uint32; ptr=ct.POINTER(W)
lib.extensions.argtypes=[ct.c_int,ptr,ct.c_int,ptr];lib.resist.argtypes=[ct.c_int,ptr,W];lib.canon.argtypes=[ct.c_int,ptr,ptr]
def arr(A):return (W*len(A))(*A)
def ext(A,d):
    b=(W*(1<<len(A)))();k=lib.extensions(len(A),arr(A),d,b)
    return b[:k]
def res(A,region=None):
    return bool(lib.resist(len(A),arr(A),(1<<len(A))-1 if region is None else region))
def can(A):
    b=arr(A);lib.canon(len(A),arr(A),b);return tuple(b)
def folded(A):
    return any(i!=j and not a&~(b|1<<j) for i,a in enumerate(A) for j,b in enumerate(A))
def save(name,v):
    with (home/name).open("wb") as f:pickle.dump(v,f)
def load(name):
    with (home/name).open("rb") as f:return pickle.load(f)
def ceiling(n):
    return min(9,23-n) if n>=14 else 9
def grow(P,d):
    K=set()
    for A in P:
        if max(map(int.bit_count,A))>d:continue
        for x in ext(A,d):
            if x:
                B=add(A,x)
                if res(B):K.add(can(B))
    return K
'''
(w/"native.py").write_text(py)
sys.path.insert(0,str(w.resolve()))
from native import *
import time
from collections import Counter
rng=random.Random(37)
for n in (6,7,8,9):
    for _ in range(6):
        while True:
            A=bits(nx.gnp_random_graph(n,rng.uniform(.25,.8),seed=rng))
            if not haspath(A,6):break
        assert set(ext(A,n))=={m for m in range(1<<n) if not haspath(add(A,m),6)}
        p=list(range(n));rng.shuffle(p)
        B=tuple(sum(1<<j for j in range(n) if A[p[i]]&(1<<p[j])) for i in range(n))
        assert can(A)==can(B) and res(A)==bool(game(A,2)[0])
P={can(bits(nx.petersen_graph()))}
assert res(next(iter(P)))
save("grow10",P)
for n in range(11,15):
    st=time.monotonic()
    P=grow(P,ceiling(n))
    if n==14:
        for s in ("M@Q?wxdXdQtSsTsi?", "M??HiidpbpvIugyo?"):
            P.add(can(bits(nx.from_graph6_bytes(s.encode()))))
    save("grow"+str(n),P)
    print("Petersen upward search + supplied seeds; n",n,"total",len(P),"fold-free by degree",
          sorted(Counter(max(map(int.bit_count,A)) for A in P if not folded(A)).items()),
          "sec",round(time.monotonic()-st,2),flush=True)
```
