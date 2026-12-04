```python
import itertools, math
from fractions import Fraction
import numpy as np
import networkx as nx
import sympy as sp

n,m,d=7,21,9
edges=list(itertools.combinations(range(n),2))
eid={e:i for i,e in enumerate(edges)}
P=np.array([[1<<eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
            for p in itertools.permutations(range(n))],dtype=np.int32)
sizes=[[] for _ in range(m+1)]
for g in nx.graph_atlas_g():
    if len(g)!=n: continue
    E=[eid[tuple(sorted(e))] for e in g.edges()]
    images=np.bitwise_or.reduce(P[:,E],axis=1,initial=0)
    sizes[len(E)].append(len(np.unique(images)))
allowed=[]
valid=[]
for k,vs in enumerate(sizes):
    a={0}
    for v in vs: a |= {t+v for t in a}
    allowed.append(sorted(a))
    table=np.zeros(math.comb(m,k)+1,dtype=bool)
    table[list(a)]=True
    valid.append(table)
nodes=list(range(5))+list(range(17,22))
def entry(k,j):
    return sp.Rational(math.comb(m,k),math.comb(m,j))*sp.prod(
        sp.Rational(k-i,j-i) for i in nodes if i!=j)
M=sp.Matrix([[entry(k,j) for j in nodes] for k in range(m+1)])
assert all(t.q==1 for t in M)
T=np.array(M,dtype=np.int64)
def prod(js):
    return np.array(list(itertools.product(*[allowed[j] for j in js])),dtype=np.int64)
left,right=prod(nodes[:5]),prod(nodes[5:])
U,V=left@T[:,:5].T,right@T[:,5:].T
# Range-join on the tightest interior shell, then check exact allowed sets.
def join_count(k):
    z=np.sort(V[:,k])
    return np.sum(np.searchsorted(z,math.comb(m,k)-U[:,k],side="right")
                  -np.searchsorted(z,-U[:,k]))
ks=list(range(5,17))
k=min(ks,key=join_count)
order=np.argsort(V[:,k])
V=V[order]
z=V[:,k].copy()
lo=np.searchsorted(z,-U[:,k])
hi=np.searchsorted(z,math.comb(m,k)-U[:,k],side="right")
print('range join layer and pairs',k,int(np.sum(hi-lo)))
todo=sorted(ks,key=lambda j:len(allowed[j])/math.comb(m,j))
weights=np.arange(22,22-2*(m+1),-2,dtype=np.int64)
total=gran=0
best=bestg=-10**20
cross=crossg=0
examples=[]
for i in range(len(U)):
    js=np.arange(lo[i],hi[i])
    for j in todo:
        if not len(js): break
        t=U[i,j]+V[js,j]
        ok=(0<=t)&(t<len(valid[j]))
        js=js[ok][valid[j][t[ok]]]
    if not len(js): continue
    C=U[i]+V[js]
    total+=len(js)
    B=2*C.sum(axis=1)-(1<<m)
    N=2*(C@weights)-(1<<m)
    good=(N>3*(1<<m))
    best=max(best,int(N.max()))
    cross+=int(good.sum())
    # Bias and each common edge singleton are multiples of 2^(1-d).
    ok=(B%(1<<(m+1-d))==0)&((N-B)%(m*(1<<(m+1-d)))==0)
    gran+=int(ok.sum())
    crossg+=int(np.sum(ok&good))
    if ok.any(): bestg=max(bestg,int(N[ok].max()))
    for t in np.flatnonzero(ok&good)[:max(0,8-len(examples))]:
        examples.append((int(B[t]),int(N[t]),C[t].tolist()))
print('shell survivors, best L, strict crossings',total,Fraction(best,1<<m),cross)
print('after granularity',gran,Fraction(bestg,1<<m),crossg)
print('crossing examples',examples)
```
