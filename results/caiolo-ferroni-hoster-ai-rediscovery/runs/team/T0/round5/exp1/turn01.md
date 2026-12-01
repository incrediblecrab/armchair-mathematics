```python
from itertools import product
from fractions import Fraction
from math import comb
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

def pg(d):
    return [(0,)*i + (1,) + u for i in range(d)
            for u in product(range(5), repeat=d-i-1)]

P = pg(3)
B = [(1,0,0), (0,1,0), (0,0,1), (1,1,1)]
def pencil(p, k):
    x,y,z = p
    return (x*(y-z) + k*y*(x-z)) % 5

R = {p for p in P if pencil(p, 0) == 0}
C = [{p for p in P if pencil(p, k) == 0} for k in (1,2,3)]
fixed = sorted(R - set(B))
extra = [sorted(c - set(B)) for c in C]
E = fixed + B + sum(extra, [])
n = len(E)
assert len(fixed) == 7 and all(len(c) == 6 and c & R == set(B) for c in C)
assert len(set(E)) == n == 17
def mask(points):
    return sum(1 << E.index(p) for p in points)

# The number of all coefficient vectors annihilating S is 5^(6-rank(S)).
V = np.array([(x*x,y*y,z*z,x*y,x*z,y*z) for x,y,z in E], dtype=np.int64)
forms = np.array(list(product(range(5), repeat=6)), dtype=np.int64)
bits = 1 << np.arange(n, dtype=np.int64)
zero_sets = ((forms @ V.T) % 5 == 0) @ bits
N = 1 << n
ann = np.bincount(zero_sets, minlength=N)
for bit in bits:
    z = ann.reshape(-1, 2, bit)
    z[:,0,:] += z[:,1,:]
rank = np.full(N, -1, dtype=np.int8)
for r in range(7):
    rank[ann == 5**(6-r)] = r
assert rank.min() == 0 and rank[-1] == 6
ids = np.arange(N, dtype=np.int64)
closure = ids.copy()
for bit in bits:
    v = rank.reshape(-1, 2, bit)
    closure.reshape(-1, 2, bit)[:,0,:] |= bit * (v[:,0,:] == v[:,1,:])
master = ids[ids == closure]
assert rank[mask(R)] == 5
for line in ([p for p in R if p[0] == 0], [p for p in R if p[1] == p[2]]):
    assert len(line) == 6 and rank[mask(line)] == 3
for c in C:
    assert rank[mask(c)] == 5 and all(rank[mask(c-{p})] == 5 for p in c)
print("fixed, base, extra(k=1,2,3):", fixed, B, extra)
print("master flat counts by rank:", np.bincount(rank[master]).tolist())

def compute(m):
    flats = np.unique(master & m)
    subs = ids[(ids & m) == ids]
    assert np.array_equal(flats, subs[(closure[subs] & m) == subs])
    levels = [flats[rank[flats] == j] for j in range(7)]
    assert levels[6].tolist() == [m]
    chains = [np.ones((1,1), dtype=np.int64)]
    aug = [np.ones((1,1), dtype=np.int64)]
    for j in range(1,7):
        upper = levels[j][:,None]
        # Column T counts chains ending here, with earlier interior ranks T.
        flags = np.ones((len(upper), 1 << (j-1)), dtype=np.int64)
        fj = np.zeros((len(upper), j+1), dtype=np.int64)
        for i in range(j):
            lower = levels[i]
            inc = csr_matrix((upper & lower) == lower, dtype=np.int64)
            if i:
                b = 1 << (i-1)
                flags[:,b:2*b] = inc @ chains[i]
            # Independently compute F* from Proposition 4.6.
            d = j-i
            term = (-1)**(d+1) * (inc @ aug[i])
            for s in range(d+1):
                fj[:,s:s+i+1] += term
        chains.append(flags)
        aug.append(fj)

    h = chains[6][0].copy()
    for b in (1,2,4,8,16):
        v = h.reshape(-1,2*b)
        v[:,b:] -= v[:,:b]
    assert h.min() >= 0
    g = [0,0,0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += int(h[31 ^ s])
    H = [0]*7
    for i,gi in enumerate(g):
        for k in range(6-2*i):
            H[k+i] += gi * comb(5-2*i,k)
    check = np.zeros(7, dtype=np.int64)
    for i in range(7):
        check[6-i:] += (-1)**(6-i) * aug[i].sum(axis=0)
    assert H == check.tolist()  # Proposition 4.7 vs Theorem 4.9
    return tuple(g), tuple(H[:6]), tuple(map(len, levels))

rows = {}
for bs,ss in product(range(16), range(1,8)):
    m = mask(fixed + [p for j,p in enumerate(B) if bs >> j & 1]
             + [p for j,block in enumerate(extra) if ss >> j & 1 for p in block])
    g,H,profile = compute(m)
    a,b,c = g
    assert min(g) > 0
    D = b*b-4*a*c
    rows[bs,ss] = (Fraction(b*b,4*a*c), D, g, H, profile)
assert len(rows) == 112

rat = {k:v[0] for k,v in rows.items()}
best = min(rat.values())
print("masks, distinct polynomials:", len(rows), len({v[2] for v in rows.values()}))
print("D range:", min(v[1] for v in rows.values()), max(v[1] for v in rows.values()))
print("minimum gamma entries:", [min(v[2][i] for v in rows.values()) for i in range(3)])
print("minimum 4b-16a-c:", min(4*b-16*a-c for _,_,(a,b,c),_,_ in rows.values()))
print("global minimum ratio and all attaining (base bits, smooth bits):", best,
      [k for k in rows if rat[k] == best])
for k,v in rows.items():
    if rat[k] == best or v[1] <= 0:
        print("extremal or nonpositive D:", k, "D,g,H,flat counts:", v[1:])
for j in (1,2,3):
    ks = [k for k in rows if k[1].bit_count() == j]
    print("smooth count, min ratio, max ratio:", j, min(rat[k] for k in ks), max(rat[k] for k in ks))
def direction(x,y):
    return "lower" if x < y else "higher" if x > y else "tie"
print("ratio after removing one retained base point:",
      dict(Counter(direction(rat[bs^(1<<i),ss], val)
                   for (bs,ss),val in rat.items() for i in range(4) if bs >> i & 1)))
print("ratio after adding one smooth member:",
      dict(Counter(direction(rat[bs,ss|(1<<i)], val)
                   for (bs,ss),val in rat.items() for i in range(3) if not (ss >> i & 1))))
```
