```python
import itertools, math
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog

n, d = 6, 7
edges = list(itertools.combinations(range(n), 2))
m = len(edges)
eid = {e:i for i,e in enumerate(edges)}
def mask(G):
    return sum(1 << eid[tuple(sorted(e))] for e in G.edges())
graphs = sorted((g for g in nx.graph_atlas_g() if len(g)==n), key=lambda g:(g.number_of_edges(),mask(g)))
reps = np.array([mask(g) for g in graphs])
sizes = np.array([g.number_of_edges() for g in graphs])
perm = np.array([[1 << eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
                 for p in itertools.permutations(range(n))], dtype=np.int64)
orb = np.full(1<<m, -1, dtype=int)
for j,g in enumerate(graphs):
    images = np.zeros(len(perm),dtype=np.int64)
    for i in range(m):
        if (reps[j] >> i)&1: images |= perm[:,i]
    assert np.all(orb[images]==-1)
    orb[images]=j
assert min(orb)>=0
mult = np.bincount(orb)
obj = mult * (m+1-2*sizes)
rows = []
for r,k in zip(reps,sizes):
    if k<=d: continue
    a = np.zeros(len(graphs), dtype=np.int64)
    s=r
    while True:
        a[orb[s]] += (-1)**(int(k)-int(s).bit_count())
        if s==0: break
        s=(s-1)&r
    rows.append(a)
A=np.stack(rows)
lp=linprog(-obj,A_eq=A,b_eq=np.zeros(len(A)),bounds=(-1,1),method='highs')
print('orbits, equations, continuous upper estimate on L:',len(obj),len(A),-lp.fun/2**m)

# Exact shell projection. For z=(h+1)/2, c[k] counts labeled positive
# inputs. c[k]/binom(m,k) is a polynomial in k of degree at most d.
allowed=[]
for k in range(m+1):
    a={0}
    for v in mult[sizes==k]: a |= {t+int(v) for t in a}
    allowed.append(sorted(a))
nodes=list(range(4))+list(range(m-3,m+1))
def interp(k,j):
    return (sp.Rational(math.comb(m,k),math.comb(m,j)) *
            sp.prod(sp.Rational(k-i,j-i) for i in nodes if i!=j))
M=sp.Matrix([[interp(k,j) for j in nodes] for k in range(m+1)])
den=int(sp.ilcm(*[t.q for t in M]))
T=np.array(den*M,dtype=np.int64)
X=np.array(list(itertools.product(*[allowed[j] for j in nodes])),dtype=np.int64)
print('shell candidates, denominator:',len(X),den)
survivors=X
for k in sorted(set(range(m+1))-set(nodes), key=lambda k:len(allowed[k])):
    vals=survivors@T[k]
    survivors=survivors[np.isin(vals,np.array(allowed[k])*den)]
counts=survivors@T.T//den
N=2*(counts@np.array([m+1-2*k for k in range(m+1)]))-2**m
print('shell survivors, exact shell upper numerator, L:',len(N),int(max(N)),sp.Rational(int(max(N)),2**m))
keep=(N>0)&(N*N>d*2**(2*m))
print('strict crossing shell profiles:',np.sum(keep))
for row,v in zip(counts[keep][:12],N[keep][:12]):
    print(int(v),row.tolist())
```
