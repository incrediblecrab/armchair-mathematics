```python
from pathlib import Path
import sys, subprocess, shutil, ctypes, time, importlib.util
import numpy as np
work=Path("/tmp/g35_fibers_5c_v_8q4")
sys.path.insert(0,str(work))
from fibers import Problem, screen

native=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <utility>
using namespace std;
constexpr unsigned P=65537;
using V=vector<pair<int,unsigned>>;
unsigned mul(unsigned x,unsigned y){return (uint64_t)x*y%P;}
unsigned inv(unsigned x){
    unsigned z=1;
    for(unsigned b=P-2;b;b>>=1,x=mul(x,x)) if(b&1) z=mul(z,x);
    return z;
}
V add(const V& a,const V& b,unsigned v){
    if(!v || b.empty()) return a;
    V c; c.reserve(a.size()+b.size());
    size_t i=0,j=0;
    while(j<b.size()){
        int k=b[j].first;
        while(i<a.size() && a[i].first<k) c.push_back(a[i++]);
        unsigned t=mul(b[j++].second,v);
        if(i<a.size() && a[i].first==k){
            t+=a[i++].second; if(t>=P)t-=P;
        }
        if(t)c.emplace_back(k,t);
    }
    c.insert(c.end(),a.begin()+i,a.end());
    return c;
}
extern "C" int ranks(int n,int m,int mp,const int*cs,const int*ws,int q,int*I,int*J,int*stats){
    vector<V> rows(m),E(n);
    vector<int> pure(n,-1);
    int nr=0;
    unsigned det=1;
    for(int phase=0;phase<2;++phase){
        vector<vector<int>> buckets(n);
        for(int i=phase?mp:0;i<(phase?m:mp);++i){
            V& rr=rows[i];
            for(int j=0;j<5;++j){
                int c=cs[5*i+j]; unsigned w=(1ull+uint64_t(q)*ws[5*i+j])%P;
                if(!phase){if(w)rr.emplace_back(c,w);}
                else rr=add(rr,E[c],w);
            }
            if(!phase)sort(rr.begin(),rr.end());
            if(!rr.empty())buckets[rr[0].first].push_back(i);
        }
        for(int c=0;c<n;++c){
            auto& L=buckets[c]; if(L.empty()) continue;
            auto it=min_element(L.begin(),L.end(),[&](int i,int j){return rows[i].size()<rows[j].size();});
            int i=*it; L.erase(it); auto& rr=rows[i];
            unsigned a=rr[0].second,ai=inv(a);
            det=mul(det,a); I[nr]=i; J[nr++]=c;
            for(auto& e:rr)e.second=mul(e.second,ai);
            for(int t:L){
                auto& v=rows[t]; v=add(v,rr,P-v[0].second);
                if(!v.empty())buckets[v[0].first].push_back(t);
            }
            if(!phase)pure[c]=i;
        }
        if(!phase){
            stats[0]=nr;
            for(int c=n-1;c>=0;--c){
                if(pure[c]<0) E[c]={{c,1}};
                else for(auto [k,t]:rows[pure[c]]) if(k!=c) E[c]=add(E[c],E[k],P-t);
            }
        }
    }
    stats[1]=det; return nr;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
print("compiler",cc,"flint",importlib.util.find_spec("flint") is not None,flush=True)
M=Problem(9,9)
print("(9,9): columns, pure rows, mixed rows, fibers:",len(M.src),M.np,len(M.cols)-M.np,len(set(u for u,k in M.src)),flush=True)
if cc:
    (work/"rank.cpp").write_text(native)
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC",str(work/"rank.cpp"),"-o",str(work/"rank.so")],check=True)
    lib=ctypes.CDLL(str(work/"rank.so"))
    arr=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    lib.ranks.argtypes=[ctypes.c_int]*3+[arr,arr,ctypes.c_int,arr,arr,arr]
    cs=np.array(M.cols,dtype=np.int32); ws=np.array(M.slopes,dtype=np.int32)
    for q in (0,1):
        start=time.monotonic()
        I=np.empty(len(M.src),np.int32); J=I.copy(); stats=np.empty(2,np.int32)
        d=lib.ranks(len(I),len(cs),M.np,cs,ws,q,I,J,stats)
        np.savez(work/f"piv_9_9_{q}.npz",I=I[:d],J=J[:d])
        print("q, pure rank, surviving coordinates, mixed rank, full rank, nullity, ordered determinant mod 65537, seconds:",
              q,stats[0],len(I)-stats[0],d-stats[0],d,len(I)-d,stats[1],round(time.monotonic()-start,2),flush=True)
else:
    I,J=screen(M,0)
    np.savez(work/"piv_9_9_0.npz",I=I,J=J)
```
