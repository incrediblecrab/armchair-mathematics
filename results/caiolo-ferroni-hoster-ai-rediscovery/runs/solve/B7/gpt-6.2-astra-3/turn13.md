```python
from math import comb,prod,isqrt
from itertools import product
from functools import lru_cache as memo
import numpy as np
# Full gain-graph frame matroid of a complete multipartite graph,
# with one joint at every vertex, gains all elements of a cyclic group of order q.
# A flat has a zero block and connected, gain-labeled blocks outside it.
# Contraction simplifies to the same construction on the contracted graph.
def canon(p):return tuple(sorted(x for x in p if x))
@memo(None)
def parts(p):
    return list(product(*(range(a+1) for a in p)))
@memo(None)
def mixed(p,q):
    # Counts partitions of p into zero vertices and k mixed blocks (size >=2).
    if len(p)<2:return (1,)
    out=[0]*(sum(p)//2+1)
    a=p[-1];rest=p[:-1]+(a-1,)
    for k,v in enumerate(mixed(canon(rest),q)):out[k]+=v
    for b in parts(rest):
        if not any(b[:-1]):continue
        c=prod(comb(i,j) for i,j in zip(rest,b))*q**sum(b)
        for k,v in enumerate(mixed(canon(i-j for i,j in zip(rest,b)),q)):out[k+1]+=c*v
    return tuple(out)
@memo(None)
def H(p,q):
    n=sum(p)
    if n==0:return (1,)
    upper={}
    for s in parts(p):
        c=prod(comb(i,j) for i,j in zip(p,s))
        for k,v in enumerate(mixed(canon(i-j for i,j in zip(p,s)),q)):
            if not v:continue
            u=canon(s+(1,)*k)
            if u!=p:upper[u]=upper.get(u,0)+c*v
    b=[0]*(n+1);b[-1]=(-1)**n
    for u,c in upper.items():
        d=n-sum(u);w=(-1)**(d+1)*c
        for k,t in enumerate(H(u,q)):
            b[k]+=w*t
            if k+d+1<=n:b[k+d+1]-=w*t
    for k in range(1,n+1):b[k]+=b[k-1]
    assert b[-1]==0 and b[:-1]==b[-2::-1]
    return tuple(b[:-1])
def gamma(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 return g
def partitions(n,lo=1):
 if n==0:yield ()
 for i in range(lo,n+1):
    for p in partitions(n-i,i):yield (i,)+p
def exact(g):
 d=len(g)-1;prev=0
 for i in range(1,d):
    L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
    a=isqrt(g[i-1]*L*L//g[i+1])
    if a/L<=prev or sum(t*(-a)**j*L**(d-j) for j,t in enumerate(g))*(-1)**i<=0:break
    prev=a/L
 else:return True
 import sympy as sp
 P=sp.Poly.from_list(g[::-1],sp.Symbol('x'));return sum(m*p.count_roots(-sp.oo,0) for p,m in P.sqf_list()[1])==d
print("complete graph joints q=1, rank 4",H((1,1,1,1),1))
ns=0
for n in range(5,16):
 for p in partitions(n):
    if len(p)>5:continue
    for q in (1,2,17,257,2**20):
      h=H(p,q);g=gamma(h);ns+=1
      if not exact(g):
        print("failure",p,q,g,h);raise SystemExit
print("exact complete multipartite gain matroid cases",ns)
```

