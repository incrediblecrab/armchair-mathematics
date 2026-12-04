```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import xor
from math import comb
import numpy as np

p, inf = 127, 127
F = (1 << p) - 1
I = 1 << inf
Q = sorted({x*x % p for x in range(1, p)})

def bits(w):
    while w:
        b = w & -w
        yield b.bit_length() - 1
        w ^= b

def rot(w, t):
    return ((w << t) & F) | (w >> (p-t))

# Extended odd-like QR code: cyclic shifts of the nonzero squares,
# with the parity coordinate at infinity. Systematize from left to right.
R = sum(1 << x for x in Q)
rows = [rot(R, i) | I for i in range(p)]
piv = []
for j in range(128):
    d = len(piv)
    k = next((k for k in range(d, len(rows)) if rows[k] >> j & 1), None)
    if k is None:
        continue
    rows[d], rows[k] = rows[k], rows[d]
    for k in range(len(rows)):
        if k != d and rows[k] >> j & 1:
            rows[k] ^= rows[d]
    piv.append(j)
G = rows[:len(piv)]
assert len(G) == 64 and not any(rows[64:])
assert all((u & v).bit_count() % 2 == 0 for u in G for v in G)

seeds = []
hits = []
for r in range(1, 6):
    n = len(seeds)
    for t in combinations(G, r):
        w = reduce(xor, t)
        if w.bit_count() == 20:
            seeds.append(w)
    hits.append(len(seeds)-n)
print("systematic pivots:", piv)
print("combinations examined:", [comb(64,r) for r in range(1,6)],
      "weight-20 hits:", hits, flush=True)

# A translation-class key: minimum among images putting a finite
# support point at 0. Every translation class here has size 127.
def key(w):
    f = w & F
    return (w & I) | min(rot(f, (-x) % p) for x in bits(f))

invneg = [inf] + [(-pow(x, -1, p)) % p for x in range(1,p)]
def orbit_keys(seed):
    S = list(bits(seed))
    images = [S] + [[0 if x == inf else invneg[(x+c) % p] for x in S]
                    for c in range(p)]
    out = set()
    for T in images:
        for a in Q:
            w = sum(1 << (inf if x == inf else a*x % p) for x in T)
            out.add(key(w))
    # Verify membership in this particular QR code independently.
    for w in out:
        assert reduce(xor, (g for i,g in zip(piv,G) if w >> i & 1), 0) == w
    return out

keys = set()
chosen = []
for w in sorted(seeds):
    if key(w) in keys:
        continue
    o = orbit_keys(w)
    assert not (o & keys)
    keys.update(o)
    chosen.append(w)
    print("orbit seed", list(bits(w)), "size", p*len(o), flush=True)
    if len(chosen) == 4:
        break
print("distinct developed words:", p*len(keys),
      "enumerated seeds outside developed orbits:", sum(key(w) not in keys for w in seeds))

Hs = [(inf,0,1,2,3,4,5), (inf,0,1,2,4,8,16)]
hm = [sum(1 << x for x in H) for H in Hs]
layers = [{}, {}]
for k in keys:
    f, e = k & F, k & I
    for t in range(p):
        w = e | rot(f,t)
        for h,m in enumerate(hm):
            u = w & m
            if u.bit_count() == 4:
                layers[h].setdefault(u,set()).add(w ^ u)

def simplexes(H):
    codes = set()
    for labels in permutations(range(1,8)):
        codes.add(tuple(sorted(
            sum(1 << x for x,l in zip(H,labels) if (a & l).bit_count() % 2)
            for a in range(1,8))))
    assert len(codes) == 30
    return sorted(codes)

for h,H in enumerate(Hs):
    outside = sorted(set(range(128))-set(H))
    index = {x:i for i,x in enumerate(outside)}
    ii,jj = np.triu_indices(16,1)
    pi,pj = np.triu_indices(121,1)
    counts = {}
    seen = set()
    for u,B in layers[h].items():
        assert not (B & seen)
        seen.update(B)
        X = np.array([[index[x] for x in bits(b)] for b in B], dtype=np.int32)
        ids = X[:,ii]*121 + X[:,jj]
        counts[u] = np.bincount(ids.ravel(),minlength=121**2).reshape(121,121)[pi,pj]
    zero = np.zeros(len(pi), dtype=np.int64)
    stats = []
    witnesses = []
    for sid,C in enumerate(simplexes(H)):
        n = sum(len(layers[h].get(u,())) for u in C)
        mult = sum((counts.get(u,zero) for u in C), zero)
        bad = np.flatnonzero(mult < 2)
        stats.append((sid,n,int(mult.min()),len(bad)))
        if len(bad):
            j = bad[0]
            witnesses.append((sid,outside[pi[j]],outside[pj[j]],int(mult[j])))
    print("H:", H, "tetrad layer sizes:", sorted(map(len,layers[h].values())))
    print("(simplex id, deduplicated blocks, minimum pair multiplicity, deficient pairs):",stats)
    print("first deficient pair (id,x,y,multiplicity):",witnesses, flush=True)
```
