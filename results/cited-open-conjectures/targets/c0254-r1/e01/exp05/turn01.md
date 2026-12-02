```python
from collections import Counter
from itertools import permutations, product
import numpy as np

# Site 3*j+i is position j+1 on path i (i=0,1,2). Black is 1.
odd = (0, 1, 2, 6, 7, 8)
even = (3, 4, 5, 9, 10, 11)

def pairings(xs):
    if not xs:
        yield ()
    else:
        for i in range(1, len(xs)):
            for rest in pairings(xs[1:i] + xs[i+1:]):
                yield ((xs[0], xs[i]),) + rest

def mask(xs):
    return sum(1 << x for x in xs)

def sites(m):
    return tuple(i for i in range(12) if (m >> i) & 1)

words = set()
for pairs in pairings(odd):
    for singles in permutations(even, 3):
        triples = [mask(ab + (e,)) for ab, e in zip(pairs, singles)]
        triples.append(mask(set(even) - set(singles)))
        words.add(tuple(sorted(triples)))
assert len(words) == 1800

def orbit(w):
    return {tuple(sorted(mask(3*(i//3) + perm[i%3] for i in sites(t))
                         for t in w)) for perm in permutations(range(3))}

# Boundary state 8*p+f records both ends of all three cut edges:
# p is the preceding column, f the following column.
hub = [0]*64
for h, f in product(range(2), range(8)):
    if (f ^ (7*h)).bit_count() >= 2:
        hub[8*(7*h)+f] = 1 << h  # bit k means k black vertices

# Cap 0 subdivides edge 1--2 of K4 on 1,2,3,4.
cap1 = {}
for path_end, root in product(range(2), repeat=2):
    weights = set()
    for a,b,c,d in product(range(2), repeat=4):
        rows = [(root, (path_end,a,b)), (a,(root,c,d)), (b,(root,c,d)),
                (c,(a,b,d)), (d,(a,b,c))]
        if all(ns.count(v) <= 1 for v,ns in rows):
            weights.add(root+a+b+c+d)
    cap1[path_end,root] = weights

caps = []
for p,f in product(range(8), repeat=2):
    caps.append({sum(x) for x in product(*[
        cap1[(p>>i)&1, (f>>i)&1] for i in range(3)])})

M = np.arange(4096, dtype=np.int32)
pop = np.array([i.bit_count() for i in range(4096)], dtype=np.int32)
cols = np.arange(8, dtype=np.int32)

def transfer(w, m):
    attached = np.zeros_like(m)
    k = pop[m].copy()
    for triple in w:
        black = pop[m & triple] <= 1  # opposite the majority
        attached |= black * triple
        k += black
    same = ~(attached ^ m) & 4095
    right = ~(m ^ (m >> 3)) & 511
    left = right << 3
    valid = ((left & right) | (same & (left | right))) == 0
    f, p = m[valid] & 7, m[valid] >> 9
    used_left = ((same | right) & 7)[valid]
    used_right = ((same | left) >> 9)[valid]
    ok_left = (~(f[:,None] ^ cols) & used_left[:,None]) == 0
    ok_right = (~(p[:,None] ^ cols) & used_right[:,None]) == 0
    i, prev, nxt = np.nonzero(ok_left[:,:,None] & ok_right[:,None,:])
    T = np.zeros((17,64,64), dtype=bool)
    T[k[valid][i], 8*prev + f[i], 8*p[i] + nxt] = True
    edges = []
    for weight in range(17):
        src,dst = np.nonzero(T[weight])
        if len(src):
            edges.append((weight, list(zip(src.tolist(), dst.tolist()))))
    return edges, np.flatnonzero(T[8].diagonal()).tolist()

def step(v, edges):
    out = [0]*64
    for k, pairs in edges:
        shifted = [x << k for x in v]
        for s,t in pairs:
            out[t] |= shifted[s]
    return out

def support(v, n):
    bits = 0
    for x, offsets in zip(v, caps):
        for c in offsets:
            bits |= x << c
    order = 16*n + 16
    return tuple(2*k-order for k in range(order+1) if bits & (1<<k))

targets = {-2,0,2}
def hits(ds):
    return tuple(sorted(targets.intersection(ds)))

hist = {n:Counter() for n in (1,2,3)}
full3, pump3, pinned3 = Counter(), Counter(), Counter()
remaining = words.copy()
nreps = 0
exceptions = []
while remaining:
    w = min(remaining)
    eq = orbit(w)
    assert eq <= remaining
    remaining -= eq
    mult = len(eq)
    edges, loops = transfer(w, M)
    v = hub.copy()
    # Mark walks visiting a boundary where an 8-black cell can be inserted
    # without changing either boundary spins or global imbalance.
    marked = [x if s in loops else 0 for s,x in enumerate(v)]
    for n in (1,2,3):
        v = step(v, edges)
        marked = step(marked, edges)
        for s in loops:
            marked[s] |= v[s]
        ds = support(v, n)
        hist[n][hits(ds)] += mult
    pm = hits(support(marked, 3))
    full3[ds] += mult
    pump3[pm] += mult
    if not pm and len(exceptions) < 8:
        exceptions.append((tuple(map(sites,w)), ds))

    fixed, _ = transfer(w, np.array([mask(odd)], dtype=np.int32))
    u = hub.copy()
    for _ in range(3):
        u = step(u, fixed)
    pin = support(u, 3)
    assert pin and max(pin) == -4
    pinned3[pin] += mult
    if nreps == 0:
        print("Example: triples, unrestricted D, pumpable targets, pinned D:",
              tuple(map(sites,w)), ds, pm, pin)
    nreps += 1

print("Labeled words / path-permutation orbits:", len(words), nreps)
print("Single-cap black counts by (path end, root):", cap1)
for n in (3,1,2):
    print("N =", n, "target hits -> labeled words:", dict(hist[n]))
print("N=3 unrestricted full D support -> labeled words:", dict(full3))
print("N=3 targets certified for every N>=3 by insertion -> labeled words:", dict(pump3))
print("N=3 odd-black/even-white full D support -> labeled words:", dict(pinned3))
print("First words without an insertion certificate:", exceptions)
```
