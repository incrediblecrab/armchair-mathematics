```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

J = ((0,1),(0,2),(1,2),(0,1,2))
def sums(v):
    x,y,z = v
    return (x+y,x+z,y+z,x+y+z)

# ear[c][d] = first k reaching (c,d+a*c) from (c,0), a=k%2.
# These normalized diagonal supports are nested: appending a digit with
# floor((q+c)/2)=c adds exactly (-1)^k*c to the four defects.
B = [np.array(sums(t)) for t in product(range(2),repeat=3)]
C = sorted({tuple(v//8 for v in sums(t)) for t in product(range(8),repeat=3)})
digits = np.array(list(product(range(4),repeat=4)),dtype=int)
base = np.array([64,16,4,1])
T = []
for sign in (1,-1):
    tr = []
    for c in C:
        assert any(tuple((q+c)//2)==c for q in B)
        cols = []
        for q in B:
            v = q+c
            cols.append(256*C.index(tuple(v//2)) +
                        ((digits + sign*(q-v%2))%4) @ base)
        tr.extend(np.array(cols).T)
    T.append(np.array(tr))
ear = {}
for i,c in enumerate(C):
    seen = np.zeros(256*len(C),bool)
    seen[256*i] = True
    e = np.full(256,99,dtype=int)
    for k in range(10):
        ids = ((digits+(k%2)*np.array(c))%4) @ base
        diag = seen[256*i+ids]
        assert np.all(diag[e<k])
        e[diag] = np.minimum(e[diag],k)
        if k<9:
            nxt = np.zeros_like(seen)
            nxt[T[k%2][seen].ravel()] = True
            seen = nxt
    assert max(e)<=9
    ear[c] = e

# Project normalized cells to p=r+8*s (mod m) where
# h=(1+8*(k%2))*s mod 32. For each projected vertex choose ANY one
# selected lift. A forbidden projected edge is retained only when all
# choices of lifts for its distinct vertices are realizable.
@lru_cache(None)
def variation(m,partition):
    t = m//64
    ds = np.zeros((1,4),int)
    for vertex in set(partition):
        v = tuple(int(i==vertex) for i in partition)
        coeff = np.array(v[3:])-sums(v[:3])
        ds = np.unique(np.concatenate([(ds+j*t*coeff)%4
                              for j in range(4//t)]),axis=0)
    return ds

@lru_cache(None)
def need(m,c,wrap,partition):
    ds = (variation(m,partition)-(m//64)*np.array(wrap))%4
    return int(ear[c][ds @ base].max())

def edge_data(m):
    # All projected triples for m=64; for m=128 start with the smaller
    # Long-Wagner test family, then add all repeated-generator triples.
    if m==64:
        triples = combinations_with_replacement(range(m),3)
    else:
        triples = sorted({tuple(sorted(t)) for x in range(m) for y in range(m)
                           for t in ((x,x,y),(x,(3*x)%m,y))})
    edges = {}
    for g in triples:
        sv = sums(g)
        c = tuple(z//8 for z in sums(tuple(x%8 for x in g)))
        raw = g+tuple(z%m for z in sv)
        order = {x:i for i,x in enumerate(dict.fromkeys(raw))}
        partition = tuple(order[x] for x in raw)
        k = need(m,c,tuple(z//m for z in sv),partition)
        edge = tuple(sorted(order))
        edges[edge] = min(k,edges.get(edge,99))
    return edges

for m in (64,128):
    edges = edge_data(m)
    print("m",m,"edges by first certified k",sorted(Counter(edges.values()).items()),
          flush=True)
    # Smaller edges imply all supersets, regardless of which triple
    # produced them. Solve only the distinct successive hypergraphs.
    goal = 5*m//8+1
    card = CardEnc.atleast(list(range(1,m+1)),goal,top_id=m,
                           encoding=EncType.cardnetwrk)
    for k in sorted(set(edges.values())):
        allowed_edges = [e for e,w in edges.items() if w<=k]
        with Solver(name='cadical195',bootstrap_with=card.clauses) as s:
            for e in allowed_edges:
                s.add_clause([-x-1 for x in e])
            s.conf_budget(18000 if m==64 else 9000)
            ok = s.solve_limited()
            print("  k",k,"edges",len(allowed_edges),"goal",goal,
                  "projected relaxation",("UNKNOWN" if ok is None else
                                           "SAT" if ok else "UNSAT"),flush=True)
            if ok is False:
                break
```
