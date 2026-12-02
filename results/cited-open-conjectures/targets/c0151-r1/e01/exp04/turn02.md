```python
import itertools
from collections import Counter
import networkx as nx
import numpy as np

E = list(itertools.combinations(range(7), 2))
C = np.array([[int(v in e) for e in E] for v in range(7)], dtype=np.int64)
J = np.ones((21,21), dtype=np.int64)
B = J + np.eye(21, dtype=np.int64) - C.T @ C
one = np.ones(21, dtype=np.int64)
# Integer Gram certificates. Store d^2 times the gap matrix for P=N/d.
grams = []
def add(name, N, d):
    grams.append((name, 4*d*d*J - 9*(d*B + N)**2))
add("zero", 0*J, 1)
for k in range(1,13):
    add("incidence"+str(k), k*(7*C.T@C-4*J), 70)
for omitted in range(7):
    V = [v for v in range(7) if v != omitted]
    D = C[V]
    add("six-point", D.T@(6*np.eye(6,dtype=np.int64)-1)@D, 12)
    for M in itertools.combinations([e for e in E if omitted not in e],3):
        if len(set(itertools.chain.from_iterable(M))) != 6:
            continue
        L = np.zeros((3,21),dtype=np.int64)
        for i,e in enumerate(E):
            for j,f in enumerate(M):
                if e == f or (omitted in e and not set(e).isdisjoint(f)):
                    L[j,i] = 1
        add("matching", L.T@(3*np.eye(3,dtype=np.int64)-1)@L, 3)
H = np.array([h for _,h in grams])
h1 = H @ one
c = h1 @ one

# Every two-level assignment w=1+t*1_S, t>=0, up to point relabeling.
# On [a,b], homogenize w using the two endpoint rays. The gap is
# nonnegative if its three quadratic coefficients are nonnegative.
ts = [(0,1),(1,4),(1,2),(1,1),(2,1),(4,1),(8,1),(16,1),(32,1),(64,1),(1,0)]
records = Counter()
misses = []
for G in nx.graph_atlas_g():
    if len(G) != 7:
        continue
    S = np.array([int(G.has_edge(*e)) for e in E],dtype=np.int64)
    A = (H@S)@S
    b = h1@S
    def cross(p,q):
        i,j=p
        k,l=q
        return i*k*A+(i*l+j*k)*b+j*l*c
    bad=[]
    for p,q in zip(ts,ts[1:]):
        ok=np.flatnonzero((cross(p,p)>=0)&(cross(p,q)>=0)&(cross(q,q)>=0))
        if not len(ok):
            bad.append((p,q))
        else:
            records[grams[ok[0]][0]]+=1
    if bad:
        misses.append((list(G.edges()),bad))
print("atlas cases",sum(len(g)==7 for g in nx.graph_atlas_g()),
      "uncovered",len(misses),"certified intervals",sum(records.values()))
print("certificate usage",dict(records))
print("first uncovered cases",misses[:8])

# Fully asymmetric full-support search. For each candidate certify the sign
# by a Gram upper bound; reserve algebraic root isolation for any misses.
rng=np.random.default_rng(20261202)
counts=Counter()
near=[]
def test(w,kind):
    w=np.asarray(w,dtype=np.int64)
    w2=H@w
    vals=w2@w
    if vals.max() >= 0:
        counts[kind,"certified"]+=1
    else:
        counts[kind,"unresolved"]+=1
        D=np.sqrt(w)
        ev=np.linalg.eigvalsh(D[:,None]*B*D)
        near.append((sum(ev[ev>0]**2)/float(sum(w))**2,kind,w.tolist()))
for r in range(3000):
    test(rng.integers(1,101,21),"box")
    test(2**rng.integers(0,14,21),"log-box")
    w=rng.integers(1,31,21)
    for e in [(0,1),(2,3),(4,5)]:
        w[E.index(e)]=rng.integers(500,1001)
    test(w,"heavy matching")
    v=rng.permutation(7)
    w=rng.integers(1,11,21)
    for i in range(7):
        w[E.index(tuple(sorted((v[i],v[(i+1)%7]))))]=rng.integers(80,401)
    test(w,"heavy cycle")
print("asymmetric counts",dict(counts))
print("highest numerical ratios needing another certificate",sorted(near,reverse=True)[:4])
```
