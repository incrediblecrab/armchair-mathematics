```python
import itertools, math
from collections import Counter
import networkx as nx
import sympy as sp

n,m,d=7,21,9
edges=list(itertools.combinations(range(n),2))
eid={e:i for i,e in enumerate(edges)}
def mask(g):
    return sum(1<<eid[tuple(sorted(e))] for e in g.edges())
import numpy as np
perm=np.array([[1<<eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
               for p in itertools.permutations(range(n))],dtype=np.int32)
graphs=sorted((g for g in nx.graph_atlas_g() if len(g)==n),key=lambda g:(g.number_of_edges(),mask(g)))
orb=np.full(1<<m,-1,dtype=np.int16)
reps=[]
for j,g in enumerate(graphs):
    r=mask(g)
    reps.append(r)
    images=np.bitwise_or.reduce(perm[:,[i for i in range(m) if r>>i&1]],axis=1,initial=0)
    assert np.all(orb[images]==-1)
    orb[images]=j
assert np.min(orb)>=0
mult=np.bincount(orb)
allowed=[]
for k in range(m+1):
    a={0}
    vs=[int(v) for r,v in zip(reps,mult) if r.bit_count()==k]
    for v in vs: a|={x+v for x in a}
    allowed.append(sorted(a))
    if k<=10: print('k, #orbits, gcd, #allowed:',k,len(vs),math.gcd(*vs),len(a))
nodes=list(range(5))+list(range(17,22))
def interp(k,j):
    return (sp.Rational(math.comb(m,k),math.comb(m,j))*
            sp.prod(sp.Rational(k-i,j-i) for i in nodes if i!=j))
M=sp.Matrix([[interp(k,j) for j in nodes] for k in range(m+1)])
den=math.lcm(*(int(t.q) for t in M))
T=np.array(den*M,dtype=np.int64)
print('half candidates, den', math.prod(map(len,allowed[:5])),den)
for k in range(5,11):
    print(k,T[k])
print('numerator weights on endpoint counts / den:',
      np.array([m+1-2*k for k in range(m+1)])@T)
```
