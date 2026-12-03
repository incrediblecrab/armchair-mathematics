```python
from pathlib import Path
import sys, subprocess, gzip, shutil, time
from functools import cache
from collections import Counter
import numpy as np

work=Path("/tmp/mac16-1n98n5ce")
sys.path.insert(0,str(work))
from core import *

# Monomial coefficients of J_p: horizontal-strip branching, scaled by c_p/c_v.
# All formal divisions below have constant term 1. HHL's bidegree bound
# for J_p[X/(1-t)] is (n(p'),n(p)); undoing the plethysm adds at most |p|
# to the t-degree, so these coefficient rectangles are exact, not samples.
@cache
def weight(p,v):
    D=hooks(p).copy()
    D.subtract(hooks(v))
    cv,cp=conj(v),conj(p)
    for i,w in enumerate(v):
        if p[i]==w: continue
        for j in range(1,w+1):
            if cv[j-1]!=cp[j-1]: continue
            l=cv[j-1]-1-i
            a,b=w-j,p[i]-j
            D[a,l+1]+=1; D[a+1,l]-=1
            D[b,l+1]-=1; D[b+1,l]+=1
    assert not D[0,0]
    return tuple(sorted((a,b,e) for (a,b),e in D.items() if e))

states={}
weights={}
rows=[]
def visit(p,r):
    key=(p,r)
    if key in states: return states[key]
    ch=[]
    for v in edges(p,r):
        z=weight(p,v)
        wid=weights.setdefault(z,len(weights))
        ch.append((visit(v,r[1:]),wid))
    idx=len(rows)
    states[key]=idx
    rows.append((adeg(p)+1,nstat(p)+sum(p)+1,int(sum(p)==16),ch))
    return idx

murows=[[r for r in P if dom(p,r)] for p in P]
for p,rr in zip(P,murows):
    for r in rr: visit(p,r)
sz=sum(8*(adeg(p)+1)*(nstat(p)+17)*len(rr) for p,rr in zip(P,murows))
print("states, distinct weights, monomial bytes:",len(rows),len(weights),sz,flush=True)
plan=work/"branch.in"
with plan.open("w") as f:
    print(len(weights),len(rows),file=f)
    for z in weights:
        print(len(z),*(y for triple in z for y in triple),file=f)
    for Q,T,emit,ch in rows:
        print(Q,T,emit,len(ch),*(y for pair in ch for y in pair),file=f)

cpp=r'''
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
struct Fac {int a,b,e;};
struct Poly {int q,t; std::vector<int64_t> c;};
static inline int64_t add(int64_t a,int64_t b){
    int64_t s;if(__builtin_add_overflow(a,b,&s)){fprintf(stderr,"addition overflow\n");exit(2);}return s;
}
static inline int64_t sub(int64_t a,int64_t b){
    int64_t s;if(__builtin_sub_overflow(a,b,&s)){fprintf(stderr,"subtraction overflow\n");exit(2);}return s;
}
int main(){
    int nw,ns;if(scanf("%d%d",&nw,&ns)!=2)return 3;
    std::vector<std::vector<Fac>> weights(nw);
    for(auto &w:weights){
        int n;scanf("%d",&n);w.resize(n);
        for(auto &f:w)scanf("%d%d%d",&f.a,&f.b,&f.e);
        std::stable_sort(w.begin(),w.end(),[](Fac x,Fac y){return x.e>y.e;});
    }
    std::vector<Poly> dp(ns);
    for(int s=0;s<ns;s++){
        int Q,T,out,n;scanf("%d%d%d%d",&Q,&T,&out,&n);
        auto &v=dp[s];v.q=Q;v.t=T;v.c.assign(Q*T,0);
        std::vector<int64_t> x(Q*T);
        if(!n){if(Q*T!=1)return 4;v.c[0]=1;}
        for(int j=0;j<n;j++){
            int h,wi;scanf("%d%d",&h,&wi);const auto &u=dp[h];
            std::fill(x.begin(),x.end(),0);
            for(int i=0;i<std::min(Q,u.q);i++)
                std::copy_n(&u.c[i*u.t],std::min(T,u.t),&x[i*T]);
            for(auto f:weights[wi]){
                if(f.a>=Q||f.b>=T)continue;
                int off=f.a*T+f.b;
                for(int l=0;l<std::abs(f.e);l++){
                    if(f.e>0){
                        for(int i=Q-1;i>=f.a;i--)
                            for(int k=(i+1)*T-1;k>=i*T+f.b;k--)
                                x[k]=sub(x[k],x[k-off]);
                    }else{
                        for(int i=f.a;i<Q;i++)
                            for(int k=i*T+f.b;k<(i+1)*T;k++)
                                x[k]=add(x[k],x[k-off]);
                    }
                }
            }
            for(int k=0;k<Q*T;k++)v.c[k]=add(v.c[k],x[k]);
        }
        if(out){if(fwrite(v.c.data(),8,Q*T,stdout)!=(size_t)(Q*T))return 5;
                std::vector<int64_t>().swap(v.c);}
    }
}
'''
(work/"branch.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17",str(work/"branch.cpp"),"-o",str(work/"branch")],check=True)
ts=time.monotonic()
with plan.open("rb") as f:
    eng=subprocess.Popen([str(work/"branch")],stdin=f,stdout=subprocess.PIPE)
    mx=0
    for pi,(p,rr) in enumerate(zip(P,murows)):
        Q,T=adeg(p)+1,nstat(p)+17
        raw=eng.stdout.read(8*Q*T*len(rr))
        assert len(raw)==8*Q*T*len(rr),(pi,eng.wait())
        ar=np.frombuffer(raw,dtype=np.int64).reshape(len(rr),Q,T)
        c=np.zeros((Q,T),dtype=np.int64);c[0,0]=1
        for (a,b),rep in hooks(p).items():
            for _ in range(rep):
                c[a:,b:]-=c[:Q-a,:T-b].copy()
        assert rr[0]==p and np.array_equal(ar[0],c),p
        mx=max(mx,int(np.max(abs(ar))))
        with gzip.open(work/("J%03d.gz"%pi),"wb",compresslevel=1) as g: g.write(raw)
    assert eng.stdout.read()==b"" and eng.wait()==0
print("exact J monomial entries:",sum(map(len,murows)),"max abs coefficient:",mx,
      "compressed bytes:",sum((work/("J%03d.gz"%i)).stat().st_size for i in range(len(P))),
      "seconds:",round(time.monotonic()-ts,2))
```
