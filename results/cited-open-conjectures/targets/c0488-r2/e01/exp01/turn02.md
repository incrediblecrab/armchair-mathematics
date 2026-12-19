```python
from itertools import product, combinations, combinations_with_replacement
from functools import reduce
from operator import xor
from collections import Counter
from random import Random
import sympy as sp

M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (0,1,3,2)
P = [p for p in product(range(4), repeat=5)
     if next((a for a in p if a), 0) == 1 and sum(map(bool,p)) % 2 == 0]
def mask(f):
    return sum(1 << i for i,p in enumerate(P) if f(p))
def bits(X):
    while X:
        b = X & -X
        yield b.bit_length()-1
        X ^= b

full = (1 << len(P))-1
diag = [mask(lambda p: p[i] != 0) for i in range(5)]
off = [0]
for i,j in combinations(range(5), 2):
    for a in (1,2,3):
        def trace(p):
            z = M[a][M[p[i]][M[p[j]][p[j]]]]
            return z ^ M[z][z]
        off.append(mask(trace))
pool = sorted({full ^ e ^ reduce(xor, (diag[i] for i in bits(d)), 0)
               for d in range(32) for e in off})
rng = Random(20261204)
sample = set()
for _ in range(50000):
    a,b,c = rng.sample(pool,3)
    X = a & b & c
    if X.bit_count() >= 22:
        sample.add(X)

mons = list(combinations_with_replacement(range(5),3))
rows = [[M[M[p[i]][p[j]]][p[k]] for i,j,k in mons] for p in P]
packed = [sum(v << (2*i) for i,v in enumerate(row)) for row in rows]
even = sum(1 << (2*i) for i in range(35))
def rank_at_most_16(X):
    B = {}
    for i in bits(X):
        y = packed[i]
        while y:
            j = (y.bit_length()-1)//2
            c = y >> (2*j)
            if j in B:
                y ^= B[j][c]
            else:
                u,v = y & even, (y >> 1) & even
                z = v | ((u ^ v) << 1)
                multiples = (0,y,z,y^z)
                B[j] = tuple(multiples[M[t][inv[c]]] for t in range(4))
                if len(B) == 17:
                    return False
                break
    return True

def kernel(X):
    A = [rows[i][:] for i in bits(X)]
    piv = []
    for j in range(35):
        h = len(piv)
        k = next((k for k in range(h,len(A)) if A[k][j]), None)
        if k is None:
            continue
        A[k],A[h] = A[h],A[k]
        A[h] = [M[inv[A[h][j]]][a] for a in A[h]]
        for k in range(len(A)):
            if k != h and A[k][j]:
                t = M[A[k][j]]
                A[k] = [u ^ t[v] for u,v in zip(A[k],A[h])]
        piv.append(j)
    K = []
    for j in range(35):
        if j not in piv:
            v = [0]*35
            v[j] = 1
            for i,k in enumerate(piv):
                v[k] = A[i][j]
            assert all(reduce(xor,(M[a][b] for a,b in zip(v,rows[i])),0) == 0
                       for i in bits(X))
            K.append(v)
    return K

xs = sp.symbols("x0:5")
z = sp.Symbol("w")
polymons = [xs[i]*xs[j]*xs[k] for i,j,k in mons]
def order(e):
    return (sum(e[:5]), tuple(-a for a in e[4::-1]), e[5])
def projective_dimension(K):
    # Present F4 as F2[w]/(w^2+w+1); the extra integral coordinate has dimension 0.
    scalar = (0,1,z,z+1)
    eqs = [sum(scalar[c]*m for c,m in zip(v,polymons) if c) for v in K]
    G = sp.groebner(eqs+[z*z+z+1], *xs,z, modulus=2, order=order)
    supports = [sum(1 << i for i,a in enumerate(f.LM(order=G.order).exponents) if a)
                for f in G.polys]
    # The cone dimension is the largest variable subset containing no LM support.
    return max(s.bit_count() for s in range(64)
               if all((s & t) != t for t in supports)) - 1

cut = mask(lambda p: p[0] == 1 and p[4] == 0 and all(p[1:4])
           and (p[1] in (1,2) or p[2] == 1))
K = kernel(cut)
ctl = (cut.bit_count(),len(K),projective_dimension(K))
print("control (points, kernel dimension, projective dimension):",ctl,flush=True)
assert ctl == (21,19,0)

low = sorted(X for X in sample if rank_at_most_16(X))
assert (len(sample),len(low)) == (19184,44)
stats = Counter()
for X in low:
    K = kernel(X)
    dim = projective_dimension(K)
    stats[X.bit_count(),35-len(K),dim] += 1
    if X == low[0] or dim == 0:
        print("mask, points, rank, projective dimension:",
              hex(X),X.bit_count(),35-len(K),dim,flush=True)
print("all full-kernel Groebner results (points, rank, projective dimension):",
      sorted(stats.items()))
```
