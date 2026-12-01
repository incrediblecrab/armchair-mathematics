```python
from math import comb
from itertools import combinations
from functools import lru_cache
import numpy as np
from random import Random
# As an exact target-independent result, flag inclusion-exclusion at the
# hyperplane rank gives gamma(H*_paving)=sum_B gamma(F*_{U_{r-1,|B|}})
#                                      - gamma(F*_{U_{r-1,n}}).
# Check directly via flags, without any root approximation.
def E(n,S):
    a=1; last=n
    for s in sorted(S,reverse=True):
        a*=comb(last,s);last=s
    return a
def subsets(X):
    for k in range(len(X)+1):
        yield from combinations(X,k)
def flagg(r,f,aug=False):
    g=[0]*((r if aug else r-1)//2+1)
    for T in subsets(range(1,r if aug else r-1)):
        if any(b==a+1 for a,b in zip(T,T[1:])):continue
        S=set(range(1,r))-set(T)
        g[len(T)]+=sum((-1)**(len(S)-len(U))*f(U) for U in subsets(S))
    return g
for r,n in [(5,12),(7,10),(8,15)]:
    # Only one large hyperplane of size n-2.
    s=n-2;c=comb(n,r-1)-comb(s,r-1)
    g=flagg(r,lambda U:E(n,U) if r-1 not in U else E(s,set(U)-{r-1})+c*E(r-1,set(U)-{r-1}))
    ff=lambda n:flagg(r-1,lambda U:E(n,U),True)
    h=[a+c*b-d for a,b,d in zip(ff(s),ff(r-1),ff(n))]
    print("paving identity",r,n,g,h,flush=True)
    assert h==g

# All marked, full-gain expansion of a graph.  For each flat enumerate
# connected nonzero blocks; the unused vertices form the zero block.
@lru_cache(None)
def parts(n):
    if n==0:return [((),0)]
    P=[]
    for blocks,z in parts(n-1):
        a=1<<(n-1)
        P.append((blocks,z+1));P.append((blocks+(a,),z))
        for i,b in enumerate(blocks):
            P.append((blocks[:i]+(b|a,)+blocks[i+1:],z))
    return P
def calc(edges,Q):
    def incid(G,b):return sum(0 for _ in ()) if not b else un(G,b)
    def un(G,b):
        v=0
        while b:a=b&-b;b-=a;v|=G[a.bit_length()-1]
        return v
    @lru_cache(None)
    def rec(G):
        n=len(G)
        if not n:return [[1] for q in Q]
        good={};nbr={}
        for b in range(1,1<<n):
            v=b&-b
            while True:
                u=v|un(G,v)&b
                if u==v:break
                v=u
            good[b]=v==b;nbr[b]=un(G,b)
        cnt={}
        for bs,z in parts(n):
            k=len(bs)
            if k==n or any(not good[b] for b in bs):continue
            g=tuple(sum(1<<j for j,t in enumerate(bs) if b!=t and nbr[b]&t) for b in bs)
            key=g,n-k-z
            cnt[key]=cnt.get(key,0)+1
        H=[[0]*n+[(-1)**n] for _ in Q]
        for (g,j),m in cnt.items():
            d=n-len(g);s=(-1)**(d+1)
            for q,row,h in zip(Q,rec(g),H):
                v=s*m*q**j
                for l,c in enumerate(row):
                    for i in range(d+1):h[i+l]+=v*c
        assert all(h[-1]==0 for h in H)
        return [h[:-1] for h in H]
    H=rec(edges);rec.cache_clear();return H
rng=Random(519);Q=(2,7,31,257,65537);cnt=0;best=(1,)
for it in range(320):
    n=rng.choice([5,6,6,7,7,8]);p=rng.random()
    G=[0]*n
    for a,b in combinations(range(n),2):
        if rng.random()<p:G[a]|=1<<b;G[b]|=1<<a
    for q,h in zip(Q,calc(tuple(G),Q)):
        d=n-1;g=[]
        for i in range(d//2+1):g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
        assert h==h[::-1]
        z=sorted(np.roots(np.array(g[::-1],float)),key=abs)
        sep=min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
        if any(abs(a.imag)>abs(a)*1e-5 for a in z):
            import sympy as sp
            t=sp.Symbol("t");P=sp.Poly.from_list(g[::-1],t).sqf_part()
            if P.count_roots(-sp.oo,0)!=P.degree():
                print("FOUND",q,G,h,g,flush=True);raise SystemExit
        cnt+=1
        if sep<best[0]:best=(sep,q,G)
print(cnt,best)
```
