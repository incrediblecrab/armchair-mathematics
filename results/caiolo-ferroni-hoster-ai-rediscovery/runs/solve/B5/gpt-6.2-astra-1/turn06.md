```python
# Full gain-graph frame matroids. Use the arrangement x_i=0 and
# x_i=g*x_j on graph edges, g in the cyclic group of all q-th roots of unity.
# In a flat some coordinates vanish; the others form connected blocks with
# fixed relative phases. Restricting the arrangement to the flat gives the
# arrangement of the simple graph on the surviving contracted blocks.
from functools import cache
from math import comb
from time import monotonic
import networkx as nx, itertools, random
import sympy as sp
x=sp.Symbol("x")
def adj(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
@cache
def parts(n):
    if not n:return ((0,()),)
    out=[];v=1<<(n-1)
    for z,b in parts(n-1):
        out.extend([(z|v,b),(z,b+(v,))])
        for i in range(len(b)):out.append((z,b[:i]+(b[i]|v,)+b[i+1:]))
    return tuple(out)
@cache
def terms(A):
    n=len(A);full=1<<n
    touch=[0]*full; con=[True]*full
    for s in range(1,full):
        v=s&-s; touch[s]=touch[s-v]|A[v.bit_length()-1]
        reach=v
        while (t:=(reach|touch[reach])&s)!=reach:reach=t
        con[s]=s==reach
    summ={}
    for z,b in parts(n):
        k=len(b)
        if k==n or not all(con[c] for c in b):continue
        B=tuple(sum(1<<j for j,c in enumerate(b) if touch[a]&c) for a in b)
        key=(n-z.bit_count()-k,B);summ[key]=summ.get(key,0)+1
    return tuple((e,B,count) for (e,B),count in summ.items())
@cache
def H(A,q):
    n=len(A)
    if not n:return (1,)
    p=[0]*n+[(-1)**n]
    for e,B,count in terms(A):
        d=n-len(B);u=(-1)**(d+1)*q**e*count
        for j,c in enumerate(H(B,q)):
            for k in range(d+1):p[k+j]+=u*c
    assert p[-1]==0 and p[:-1]==p[-2::-1]
    return tuple(p[:-1])
def gamma(h):
    d=len(h)-1;a=list(h[:d//2+1])
    for i in range(len(a)):
        for j in range(i+1,len(a)):a[j]-=a[i]*comb(d-2*i,j-i)
    return a
def real(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,e in p.sqf_list()[1])
print("K6 gain 1",H(adj(nx.complete_graph(6)),1),flush=True)
start=monotonic();tests=0;bad=None;tight=1
atlas=[g for g in nx.graph_atlas_g() if len(g)>=5]
random.Random(8182).shuffle(atlas)
for G in atlas:
    A=adj(G)
    for q in [1,2,7,1009,10**9]:
        h=H(A,q);g=gamma(h);tests+=1
        if not real(g):bad=(A,q,h,g);break
        if len(g)==3:tight=min(tight,1-4*g[0]*g[2]/g[1]**2)
    if bad or monotonic()-start>210:break
print("Gain graphs",tests,"failure",bad,"tightest quadratic",tight)
```
