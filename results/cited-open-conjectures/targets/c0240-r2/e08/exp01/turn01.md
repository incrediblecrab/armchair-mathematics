```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, lcm
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rotations(p, x):
    M = (1 << p) - 1
    return tuple(((x << i) | (x >> (p-i))) & M for i in range(p))

def maximal(masks):
    out = []
    for x in sorted(set(masks), key=int.bit_count, reverse=True):
        if not any(x & y == x for y in out):
            out.append(x)
    return tuple(out)

def strict(p):
    N = 1 << p
    rot = [rotations(p, x) for x in range(N)]
    types = sorted({min(r) for r in rot} - {0, N-1})
    tbit = {v: 1 << i for i,t in enumerate(types) for v in rot[t]}
    tbit.update({0: 0, N-1: 0})
    zero = [sum(1 << x for x in range(N) if not (x & s)) for s in range(N)]
    alltypes = (1 << len(types)) - 1
    allwords = (1 << N) - 1
    # A subspace is the bitset of its words. Rotation orbits of subspaces
    # suffice: any incoming flag can be rotated to end at the chosen representative.
    layer = {1: (alltypes,)}
    dims = [1]
    norbits = [1]
    for d in range(p):
        owner = {}
        incoming = defaultdict(set)
        good = {}
        for U, paths in layer.items():
            words = tuple(bits(U))
            remaining = allwords ^ U
            while remaining:
                x = (remaining & -remaining).bit_length() - 1
                coset = sum(1 << (x ^ y) for y in words)
                remaining ^= coset
                V = U | coset
                if V not in owner:
                    vs = tuple(bits(V))
                    for h in range(p):
                        owner[sum(1 << rot[y][h] for y in vs)] = V
                    # Kernel size of restriction to s is |V intersect zero[s]|.
                    good[V] = sum(
                        1 << i for i,t in enumerate(types)
                        if len({(V & zero[s]).bit_count() for s in rot[t]}) == 1
                    )
                rep = owner[V]
                incoming[rep].update(q & good[rep] for q in paths)
        layer = {v: maximal(qs) for v,qs in incoming.items()}
        dims.append(len(owner))
        norbits.append(len(layer))
    assert sum(dims) == {5:374, 7:29212}[p]
    top, = layer.values()
    ok = np.zeros(1 << len(types), dtype=np.bool_)
    ok[list(top)] = True
    for i in range(len(types)):
        a = ok.reshape(-1, 2, 1 << i)
        a[:,0,:] |= a[:,1,:]
    obstructions = [int(x) for x in np.flatnonzero(~ok)
                    if all(ok[int(x) ^ (1 << i)] for i in bits(int(x)))]
    print("p", p, "subspaces by dimension", dims, "rotation orbits", norbits)
    print("partial type representatives (bit i = coordinate i):", types)
    print("maximal passing collections", len(top),
          "minimal failing collections", len(obstructions))
    print("minimal failing collections by cardinality",
          dict(sorted(Counter(x.bit_count() for x in obstructions).items())))
    if len(obstructions) <= 120:
        print("minimal failing collections (bit i = type index):", sorted(obstructions))
    else:
        print("first 30 minimal failures:", sorted(obstructions, key=lambda x:(x.bit_count(),x))[:30])
    return tbit, ok

def affine(q):
    for a in range(1,q):
        for b in range(q):
            yield tuple((a*x+b) % q for x in range(q))

def cycles(perm):
    seen = set()
    lengths = []
    for i in range(len(perm)):
        if i not in seen:
            j, n = i, 0
            while j not in seen:
                seen.add(j)
                j, n = perm[j], n+1
            lengths.append(n)
    return tuple(sorted(lengths))

def burnside_direction(p, tbit, ok):
    m = 35 // p
    outer = Counter(map(cycles, affine(m)))
    total, passed = [0]*36, [0]*36
    for f in affine(p):
        fmask = [sum(1 << f[i] for i in bits(s)) for s in range(1 << p)]
        @lru_cache(None)
        def options(ell):
            c = Counter()
            for s in range(1 << p):
                t, used = s, 0
                for _ in range(ell):
                    used |= tbit[t]
                    t = fmask[t]
                if t == s:
                    c[ell*s.bit_count(), used] += 1
            return c
        for lens,mult in outer.items():
            dp = {(0,0):1}
            for ell in lens:
                nd = defaultdict(int)
                opts = tuple(options(ell).items())
                for (b,mask),n in dp.items():
                    for (inc,extra),k in opts:
                        nd[b+inc, mask|extra] += n*k
                dp = nd
            counts = [0]*36
            for (b,mask),n in dp.items():
                counts[b] += n
                if ok[mask]:
                    passed[b] += mult*n
            # Independent fixed-B polynomial on all 35 individual positions.
            poly = [1] + [0]*35
            for i in lens:
                for j in cycles(f):
                    ell = lcm(i,j)
                    for _ in range(gcd(i,j)):
                        for b in range(35,ell-1,-1):
                            poly[b] += poly[b-ell]
            assert counts == poly
            for b,n in enumerate(counts):
                total[b] += mult*n
    order = m*(m-1)*p*(p-1)
    assert all(x % order == 0 for x in total+passed)
    return [x//order for x in total], [x//order for x in passed]

# Verify the stated adjacent-pair example, including a complete ordered basis.
rows = (21,26,1,2,4)
span = {0}
adj_profile = []
for r in rows:
    assert r not in span
    span |= {r ^ x for x in span}
    ranks = {len({x & s for x in span}).bit_length()-1 for s in rotations(5,3)}
    assert len(ranks) == 1
    adj_profile.append(ranks.pop())
print("adjacent-pair example: rows", rows, "ranks", adj_profile, flush=True)

cover = {}
for p in (5,7):
    tbit, ok = strict(p)
    total, cover[p] = burnside_direction(p,tbit,ok)
    if p == 5:
        baseline = total
    else:
        assert baseline == total
    print("direction complete", p, flush=True)
print("b Burnside strict_p5 strict_p7 (columns overlap; not added)")
for b in range(4,26):
    print(b, baseline[b], cover[5][b], cover[7][b])
print("target-range sums:", *(sum(a[4:26]) for a in (baseline, cover[5], cover[7])))
```
