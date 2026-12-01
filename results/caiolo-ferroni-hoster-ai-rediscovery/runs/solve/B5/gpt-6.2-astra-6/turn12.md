```python
# Exact census for all simple graphs on at most seven vertices.  A graphic
# flat is a vertex partition whose blocks each induce a connected subgraph.
import networkx as nx
import numpy as np
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter
@lru_cache(None)
def parts(n):
    if not n:return [()]
    bit=1<<(n-1)
    return [p+(bit,) for p in parts(n-1)]+[
        p[:j]+(v|bit,)+p[j+1:] for p in parts(n-1) for j,v in enumerate(p)]
@lru_cache(None)
def data(n):
    P=[[a for a in parts(n) if len(a)==n-j] for j in range(n)]
    below={}
    for i in range(1,n):
        for j in range(1,i):
            below[i,j]=np.array([[all(any(u&v==u for v in p) for u in t) for t in P[j]] for p in P[i]],dtype=np.int64)
    return P,below
def gamma(G,r):
    n=len(G);P,below=data(n)
    adj=[sum(1<<j for j in G[i]) for i in range(n)]
    conn=set()
    for b in range(1,1<<n):
        seen=todo=b&-b
        while todo:
            i=todo&-todo;todo-=i
            new=b&~seen&adj[i.bit_length()-1];todo|=new;seen|=new
        if seen==b:conn.add(b)
    rows={};flags=np.ones(1<<(r-1),dtype=np.int64)
    for i in range(1,r):
        v=np.ones((len(P[i]),1<<(i-1)),dtype=np.int64)
        for j in range(1,i):
            v[:,1<<(j-1):1<<j]=below[i,j]@rows[j]
        ok=np.array([all(b in conn for b in p) for p in P[i]])
        v[~ok,:]=0;rows[i]=v
        flags[1<<(i-1):1<<i]=v.sum(axis=0)
    # No overflow: every flag count is bounded by the number of maximal
    # chains for K_7, namely 56700; Mobius inversion uses at most 32 terms.
    for j in range(r-1):
        m=flags.reshape(-1,2,1<<j);m[:,1]-=m[:,0]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1):g[s.bit_count()]+=int(flags[-1-s])
    return g
counts=Counter();best={}
for G in nx.graph_atlas_g():
    r=len(G)-nx.number_connected_components(G)
    if r<5:continue
    a,b,c=gamma(G,r)
    counts[r]+=1
    assert min(a,b,c)>0
    d=b*b-4*a*c
    if d<0:
        print("counterexample",G.edges(),r,(a,b,c),d);break
    ratio=Fraction(b*b,4*a*c)
    if r not in best or ratio<best[r][0]:best[r]=(ratio,list(G.edges()),(a,b,c))
else:print("exact quadratic discriminant census",counts,best)
```


