```python
from itertools import product
from functools import lru_cache
from collections import Counter
import ctypes, ctypes.util, importlib.util, shutil, subprocess, tempfile, time
from pathlib import Path
import numpy as np

P = 65537
r = (0,0,0,1,2)

@lru_cache(None)
def comp(d,n):
    if n == 1: return ((d,),)
    return tuple((i,)+t for i in range(d+1) for t in comp(d-i,n-1))

def bounded(d,w):
    if len(w)==1:
        if 0<=d<=w[0]: yield (d,)
        return
    for i in range(max(0,d-sum(w[1:])),min(d,w[0])+1):
        for v in bounded(d-i,w[1:]): yield (i,)+v

def inc(v,j,t): return v[:j]+(v[j]+t,)+v[j+1:]
def wt(k): return tuple(x+3*y for x,y in zip(r,k))

def problem(x,b):
    K=(x+b-3)//3
    src=sorted((u,k) for k in comp(K,5) for u in bounded(b,wt(k)))
    idx={z:i for i,z in enumerate(src)}
    pure,mix=[],[]
    for s in range(1,K+1):
        for h in range(max(0,3*s-x),min(b,3*s)+1):
            for a in comp(K-s,5):
                w=wt(a)
                for v in bounded(b-h,w):
                    z=((s,h,a,v),tuple(idx[inc(v,j,h),inc(a,j,s)] for j in range(5)),w)
                    (mix if h else pure).append(z)
    pure.sort(key=lambda t:(t[0][3],t[0][0],t[0][2]))
    rows=pure+mix
    return src,len(pure),np.array([t[1] for t in rows],np.int32),np.array([t[2] for t in rows],np.int32)

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>
using namespace std;
constexpr unsigned P=65537;
using V=vector<pair<int,unsigned>>;
unsigned mul(unsigned x,unsigned y){return (uint64_t)x*y%P;}
unsigned inv(unsigned x){
    unsigned z=1;for(unsigned b=P-2;b;b>>=1,x=mul(x,x))if(b&1)z=mul(z,x);return z;
}
V add(const V& a,const V& b,unsigned v){
    if(!v || b.empty())return a;
    V c;c.reserve(a.size()+b.size());size_t i=0,j=0;
    while(j<b.size()){
        int k=b[j].first;while(i<a.size()&&a[i].first<k)c.push_back(a[i++]);
        unsigned t=mul(b[j++].second,v);
        if(i<a.size()&&a[i].first==k){t+=a[i++].second;if(t>=P)t-=P;}
        if(t)c.emplace_back(k,t);
    }
    c.insert(c.end(),a.begin()+i,a.end());return c;
}
extern "C" int ranks(int n,int m,int mp,const int*cs,const int*ws,int q,int*stats){
    vector<V> rr(m),E(n);vector<int> pure(n,-1);
    int nr=0;unsigned det=1;
    for(int phase=0;phase<2;++phase){
        vector<vector<int>> buckets(n);
        for(int i=phase?mp:0;i<(phase?m:mp);++i){
            auto& row=rr[i];
            for(int j=0;j<5;++j){
                int c=cs[5*i+j]; unsigned w=(1ull+uint64_t(q)*ws[5*i+j])%P;
                if(!phase){if(w)row.emplace_back(c,w);}else row=add(row,E[c],w);
            }
            if(!phase)sort(row.begin(),row.end());
            if(!row.empty())buckets[row[0].first].push_back(i);
        }
        for(int c=0;c<n;++c){
            auto& L=buckets[c];if(L.empty())continue;
            auto it=min_element(L.begin(),L.end(),[&](int i,int j){return rr[i].size()<rr[j].size();});
            int i=*it;L.erase(it);auto& row=rr[i];
            unsigned a=row[0].second,ai=inv(a);
            det=mul(det,a);++nr;for(auto& t:row)t.second=mul(t.second,ai);
            for(int j:L){auto& v=rr[j];v=add(v,row,P-v[0].second);
                if(!v.empty())buckets[v[0].first].push_back(j);}
            if(!phase)pure[c]=i;
        }
        if(!phase){
            stats[0]=nr;
            for(int c=n-1;c>=0;--c){
                if(pure[c]<0)E[c]={{c,1}};
                else for(auto [k,t]:rr[pure[c]])if(k!=c)E[c]=add(E[c],E[k],P-t);
            }
        }
    }
    stats[1]=det;return nr;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
print("tools",cc,"flint module",importlib.util.find_spec("flint") is not None,
      "libraries",[(s,ctypes.util.find_library(s)) for s in ("flint","gmp","ntl","linbox")],flush=True)
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"rank.cpp").write_text(cpp)
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC",str(p/"rank.cpp"),"-o",str(p/"rank.so")],check=True)
    lib=ctypes.CDLL(str(p/"rank.so"))
    arr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    lib.ranks.argtypes=[ctypes.c_int]*3+[arr,arr,ctypes.c_int,arr]
    src,mp,cs,ws=problem(9,9)
    n=len(src)
    print("(9,9) columns,pure rows,mixed rows,fibers",n,mp,len(cs)-mp,len(set(u for u,k in src)),flush=True)
    for q in (0,1):
        t=time.monotonic(); stats=np.empty(2,np.int32)
        d=lib.ranks(n,len(cs),mp,cs,ws,q,stats)
        print("q,pure rank,survivors,mixed rank,total rank,nullity,pivot det mod 65537,seconds",
              q,int(stats[0]),n-int(stats[0]),d-int(stats[0]),d,n-d,int(stats[1]),round(time.monotonic()-t,2),flush=True)

for N in (15,18):
    old=np.zeros(3,dtype=int)
    for b in range(N//2+1):
        dim=sw=cy=0
        for k in comp((N-3)//3,5):
            for u in bounded(b,wt(k)):
                dim+=1
                sw+=int(k[0]==k[1] and u[0]==u[1])
                cy+=int(k[0]==k[1]==k[2] and u[0]==u[1]==u[2])
        mult=np.array([(dim+3*sw+2*cy)//6,(dim-3*sw+2*cy)//6,(dim-cy)//3])
        print("highest weight source dimensions (N,b : trivial,sign,primitive standard)",N,b,tuple(int(i) for i in mult-old))
        old=mult
```
