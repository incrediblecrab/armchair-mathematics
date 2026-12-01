```python
from math import comb
from collections import Counter
import networkx as nx, numpy as np, sympy as sp, time
t=time.time()
atlas=nx.graph_atlas_g()
gs=[g for g in atlas if len(g)==7]
ix=lambda i,j: max(i,j)*(max(i,j)-1)//2+min(i,j)
def mask(g):return sum(1<<ix(i,j) for i,j in g.edges())
def chunks(p):
    rows=[]
    for k in range(0,21,7):
        a=[0]
        for j in p[k:k+7]:a+=[u|(1<<j) for u in a]
        rows.append(np.array(a,dtype='i'))
    return rows
# Enumerate the graph masks up to vertex permutations.
from itertools import permutations
reps=np.array([mask(g) for g in gs],dtype='i')
lk=np.full(1<<21,-1,dtype='i');nums=np.arange(len(gs))
for P in permutations(range(7)):
    a,b,c=chunks([ix(P[i],P[j]) for j in range(7) for i in range(j)])
    lk[a[reps&127]|b[(reps>>7)&127]|c[reps>>14]]=nums
assert np.min(lk)>=0
nn=len(gs)
edges=[g.number_of_edges() for g in gs]
cyclic=[not list(nx.bridges(g)) for g in gs]
ranks=[m-7+nx.number_connected_components(g) for m,g in zip(edges,gs)]
counts=np.zeros((nn,nn),dtype=np.int64)
h=[None]*nn;x=sp.symbols('x')
results=Counter();bad=[]
for i in sorted(range(nn),key=lambda j:edges[j]):
    m=edges[i];g=gs[i];r=ranks[i]
    for u,v in g.edges():
        j=lk[mask(g)^(1<<ix(u,v))]
        counts[i]+=counts[j]
    counts[i]//=np.maximum(1,m-np.array(edges))
    counts[i,i]=1
    if not cyclic[i]:continue
    if not r:h[i]=[1];continue
    a=[(-1)**(1+r)]*r
    for j in (np.flatnonzero(counts[i]) if m else []):
        if j==i or not cyclic[j] or not ranks[j]:continue
        d=r-ranks[j];w=int(counts[i,j])*(-1)**(1+d)
        for l,v in enumerate(h[j]):
            for k in range(d+1):a[l+k]+=v*w
    h[i]=a;v=a.copy();gamma=[]
    for k in range((r-1)//2+1):
        gamma.append(v[k])
        for z in range(r-2*k):v[z+k]-=v[k]*0+gamma[k]*comb(r-1-2*k,z)
    assert not any(v) and min(gamma)>0
    f=sp.Poly.from_list(gamma[::-1],x).sqf_part()
    if f.count_roots(-sp.oo,0)!=f.degree():bad.append((i,list(g.edges()),h[i],gamma))
    results[r]+=1
print("cographic up to 7 vertices (padded), counts by positive rank",sorted(results.items()),"failures",bad[:2],"elapsed",round(time.time()-t))
```

