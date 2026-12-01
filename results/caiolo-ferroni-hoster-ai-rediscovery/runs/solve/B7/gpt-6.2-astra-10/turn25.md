```python
from math import comb
from itertools import permutations
from collections import Counter
import networkx as nx, numpy as np, sympy as sp, time
start=time.monotonic();n=7
# Simultaneously enumerate all cographic matroids of simple graphs on <=7
# vertices. Pad with isolated vertices to reuse one table of graph types.
graphs=[g for g in nx.graph_atlas_g() if len(g)==n]
graphs.sort(key=lambda g:g.number_of_edges())
pairs=[(i,j) for i in range(n) for j in range(i)]
idx={frozenset(e):i for i,e in enumerate(pairs)}
per=np.array([[1<<idx[frozenset((p[i],p[j]))] for i,j in pairs] for p in permutations(range(n))],dtype=np.int32)
lookup=np.full(1<<len(pairs),-1,dtype=np.int16)
masks=[]
for k,g in enumerate(graphs):
    ed=[idx[frozenset(e)] for e in g.edges()]
    masks.append(sum(1<<j for j in ed))
    lookup[per[:,ed].sum(axis=1)]=k
assert lookup.min()==0
D=[];mu=[];bridgeless=[]
for k,(mask,g) in enumerate(zip(masks,graphs)):
    e=mask.bit_count()
    lo=Counter()
    for j in range(21):
        if mask>>j&1:lo.update(D[int(lookup[mask^(1<<j)])])
    for h in lo:
        d=e-masks[h].bit_count()
        assert lo[h]%d==0
        lo[h]//=d
    lo[k]=1;D.append(lo)
    mu.append(e-len(g)+nx.number_connected_components(g))
    bridgeless.append(not any(True for _ in nx.bridges(g)))
# Contracting the flat E(G)\E(H) in M*(G) gives M*(H). Such a flat
# occurs precisely when H has no bridges. Rank of M*(H) is its nullity.
x=sp.symbols('x')
def gamma(h):
    p=h[:];d=len(p)-1;g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p)
    return g
def real(g):
    if len(g)<=2:return min(g)>=0
    d=len(g)-1;rr=np.roots(g[::-1])
    if all(z.imag==0 and z.real<0 for z in rr):
        R=sorted(-float(z.real) for z in rr);ok=True
        for j,(a,b) in enumerate(zip(R,R[1:]),1):
            t,v=(-((a*b)**.5)).as_integer_ratio()
            if (-1)**j*sum(c*t**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True
    p=sp.Poly.from_list(g[::-1],x)
    return min(g)>=0 and sum(m for _,m in p.intervals())==d
H={};hist=Counter()
for i,D0 in enumerate(D):
    if not bridgeless[i]:continue
    r=mu[i]
    if not r:H[i]=[1];continue
    p=[0]*r+[(-1)**r]
    for j,m in D0.items():
        if j==i or not bridgeless[j]:continue
        d=r-mu[j]
        for k,a in enumerate(H[j]):
            z=(-1)**(d+1)*m*a
            for v in range(d+1):p[k+v]+=z
    assert p.pop()==0
    H[i]=p;g=gamma(p);hist[r]+=1
    if not real(g):print("HIT cographic",list(graphs[i].edges()),p,g);break
else:
    print("All cographic matroids from graphs on <=7 vertices passed, via",len(H),"bridgeless graph types (including rank 0).")
    print("rank histogram",sorted(hist.items()))
    print("gamma of cographic K7:",gamma(H[len(graphs)-1]))
print("seconds",round(time.monotonic()-start,1))
```
