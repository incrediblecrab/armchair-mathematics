```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor
from random import Random

# 2 = w, 3 = w+1, w^2 = w+1. Addition is XOR.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (0,1,3,2)
def first(p):
    return next((v for v in p if v), 0)

P = [p for p in product(range(4), repeat=5)
     if first(p) == 1 and sum(v != 0 for v in p) % 2 == 0]
assert len(P) == 165
idx = {p:i for i,p in enumerate(P)}
full = (1 << len(P)) - 1
def mask(pred):
    return sum(1 << i for i,p in enumerate(P) if pred(p))

tuples = sorted((a for a in product(range(4), repeat=5)
                 if sum(a) == 3 and 3 not in a[1:4]), reverse=True)
def H(a):
    return sum(a[i]*3**(3-i) for i in range(4))
print("lex indices 15,16:", [(a,H(a)) for a in tuples[14:16]])

diag = [mask(lambda p: p[i] != 0) for i in range(5)]
off = [0]
for i,j in combinations(range(5), 2):
    for a in (1,2,3):
        def nonzero_trace(p):
            z = M[a][M[p[i]][M[p[j]][p[j]]]]
            return (z ^ M[z][z]) != 0
        off.append(mask(nonzero_trace))
pool = sorted({full ^ e ^ reduce(xor, (diag[i] for i in range(5) if d >> i & 1), 0)
               for d in range(32) for e in off})
print("forms, distinct zero masks:", 32*len(off), len(pool))

mons = list(combinations_with_replacement(range(5), 3))
rows = [sum(M[M[p[i]][p[j]]][p[k]] << (2*c) for c,(i,j,k) in enumerate(mons))
        for p in P]
even = sum(1 << (2*i) for i in range(len(mons)))
def twice(y):
    a, b = y & even, (y >> 1) & even
    return b | ((a ^ b) << 1)
def rank(X):
    piv = [None]*len(mons)
    n = 0
    while X:
        bit = X & -X
        X ^= bit
        y = rows[bit.bit_length()-1]
        while y:
            j = (y.bit_length()-1)//2
            c = y >> (2*j)
            if piv[j] is not None:
                y ^= piv[j][c]
            else:
                z = twice(y)
                multiples = (0,y,z,y^z)
                piv[j] = tuple(multiples[M[t][inv[c]]] for t in range(4))
                n += 1
                break
    return n

grid = mask(lambda p: p[0] == 1 and p[4] == 0 and all(p[1:4]))
cut = grid & mask(lambda p: p[1] in (1,2) or p[2] == 1)
print("control (points, cubic rank):", [(X.bit_count(),rank(X)) for X in (grid,cut)])
assert (grid.bit_count(),rank(grid),cut.bit_count(),rank(cut)) == (27,17,21,16)

# Enumerate all rational lines capable of supplying a four-point obstruction.
lines = set()
for i,j in combinations(range(len(P)), 2):
    L = (1 << i) | (1 << j)
    for t in (1,2,3):
        v = tuple(a ^ M[t][b] for a,b in zip(P[i],P[j]))
        s = inv[first(v)]
        k = idx.get(tuple(M[s][a] for a in v))
        if k is not None:
            L |= 1 << k
    if L.bit_count() >= 4:
        lines.add(L)
assert len(lines) == 297 and all(L.bit_count() == 5 for L in lines)
lines = sorted(lines)

seed = 20261204
rng = Random(seed)
all_X = Counter()
for _ in range(50000):
    a,b,c = rng.sample(pool,3)
    all_X[a & b & c] += 1
eligible = sorted(X for X in all_X if X.bit_count() >= 22)
hist, unobstructed, lows = Counter(), Counter(), []
for X in eligible:
    h = rank(X)
    hist[h] += 1
    forced = any((X & L).bit_count() >= 4 for L in lines)
    if not forced:
        unobstructed[h] += 1
    if h <= 16:
        lows.append((X,h,forced))
print("seed, distinct intersections, eligible draws, distinct eligible:",
      seed, len(all_X), sum(all_X[X] for X in eligible), len(eligible))
print("rank histogram, all distinct eligible:", sorted(hist.items()))
print("rank histogram, no four collinear:", sorted(unobstructed.items()))
print("low ranks by (points,rank,forced line):",
      sorted(Counter((X.bit_count(),h,f) for X,h,f in lows).items()))
print("first low masks (hex,rank,forced line):", [(hex(X),h,f) for X,h,f in lows[:8]])
```
