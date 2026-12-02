```python
from itertools import product, accumulate
from math import comb
import numpy as np

# G[a-3,b-3,j,i] is the coefficient of binom(m,j) in gamma_i.
G = np.zeros((3, 7, 7, 4), dtype=object)
stable = [S for S in range(32) if not (S & (S << 1))]

def petal(s, increments):
    ranks = tuple(accumulate(increments))
    return (1, 2*s, s*s+2, 2*s*s+2*s)[(1 in ranks) + 2*(2 in ranks)]

for mask in range(64):
    # Theorem 4.9, with flag h obtained by inclusion-exclusion from flag f.
    W = [0]*4
    for S in stable:
        U = 63 ^ S
        if not (mask & ~U):
            W[S.bit_count()] += (-1)**(U.bit_count()-mask.bit_count())
    T = [r for r in range(1,7) if mask & (1 << (r-1))]
    gaps = tuple(y-x for x,y in zip([0]+T, T))
    states = list(product(*(range(d+1) for d in gaps)))
    idx = {v:i for i,v in enumerate(states)}
    local = [v for v in states if sum(v) <= 3]
    edges = []
    for v in local:
        if sum(v):
            edges.append((v, [(i, idx[tuple(x+y for x,y in zip(u,v))])
                              for i,u in enumerate(states)
                              if all(x+y <= d for x,y,d in zip(u,v,gaps))]))
    finish = [[(idx[tuple(d-x for d,x in zip(gaps,v))], petal(a,v))
               for v in local] for a in range(3,6)]
    for ib,b in enumerate(range(3,10)):
        transitions = [(petal(b,v), es) for v,es in edges]
        q = [1]+[0]*(len(states)-1)
        for j in range(7):
            for ia,terms in enumerate(finish):
                f = sum(q[i]*w for i,w in terms)
                for k,w in enumerate(W):
                    G[ia,ib,j,k] += w*f
            nq = [0]*len(q)
            for w,es in transitions:
                for i,h in es:
                    nq[h] += w*q[i]
            q = nq

def differences(arr, axis):
    row = np.moveaxis(arr, axis, 0)
    out = []
    while len(row):
        out.append(row[0].copy())
        row = row[1:] - row[:-1]
    return np.moveaxis(np.stack(out), 0, axis)

def evaluate(arr, axis, offsets):
    row = np.moveaxis(arr, axis, 0)
    B = np.array([[comb(n,k) for k in range(len(row))] for n in offsets], dtype=object)
    return np.moveaxis(np.tensordot(B, row, axes=(1,0)), 0, axis)

G = differences(differences(G, 0), 1)
def gamma_grid(aa,bb,mm):
    return evaluate(evaluate(evaluate(G, 0, [a-3 for a in aa]), 1,
                             [b-3 for b in bb]), 2, mm)

def discriminant(g):
    A,B,C,D = np.moveaxis(g,-1,0)
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

for a,b,m in [(3,3,2),(4,3,2),(3,4,2),(1000,3,2),(3,1000,2),(3,3,1000)]:
    g = gamma_grid([a],[b],[m])
    print("sample", (a,b,m), "gamma", g.ravel().tolist(), "disc", discriminant(g).item())

# A sign certificate for ALL integer triples, not just the evaluation grid:
# disc has separate degrees <= (8,24,24), since a petal of b-degree e
# spends at least e ranks. Expand exactly in the shifted binomial basis.
V = discriminant(gamma_grid(range(3,12),range(3,28),range(2,27)))
N = differences(differences(differences(V,0),1),2)
bad = np.argwhere(N < 0)
print("disc Newton coefficients about (3,3,2):",
      "positive", np.count_nonzero(N>0), "negative", len(bad),
      "zero", np.count_nonzero(N==0), "constant", N[0,0,0])
print("first negative coefficients", [(p.tolist(), N[tuple(p)]) for p in bad[:8]])
print("nonpositive discriminants on interpolation grid", np.argwhere(V<=0)[:12].tolist())
```
