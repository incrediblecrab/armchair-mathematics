```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np

def mask(xs):
    return sum(1 << x for x in xs)

def rot(h, a):
    return ((h << a) | (h >> (16 - a))) & 65535

@lru_cache(None)
def mul(h, u):
    return mask((u*x) % 16 for x in range(16) if h >> x & 1)

# Affine maps (x,y) -> (u*x+a+2*b*y,y), and row swap (x,y)->(x,1-y).
# Since the hole counts differ, row swap exactly doubles each oriented orbit.
def oriented_orbit(h, g):
    orbit = set()
    for u in range(1, 16, 2):
        L = [rot(mul(h, u), a) for a in range(16)]
        R = [rot(mul(g, u), a) for a in range(16)]
        orbit.update((L[a], R[c]) for a in range(16) for c in range(a % 2, 16, 2))
    return orbit

holes = [[mask(q) for q in combinations(range(16), k)] for k in range(6)]
manifest = []
for k in (3, 4, 5):
    seen = set()
    for h in holes[k]:
        for g in holes[5-k]:
            if (h, g) in seen:
                continue
            orbit = oriented_orbit(h, g)
            assert (h, g) in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            manifest.append((h, g, 2*len(orbit)))
    assert len(seen) == comb(16, k)*comb(16, 5-k)
assert sum(w for _, _, w in manifest) == comb(32, 5) == 201376
print("mask orbit sizes (size: number of orbits):",
      sorted(Counter(w for _, _, w in manifest).items()), flush=True)

def impose(B, v):
    while v:
        p = v.bit_length()-1
        if p not in B:
            B[p] = v
            return
        v ^= B[p]

eight = [[] for _ in range(16)]
for q in combinations(range(16), 8):
    eight[sum(q) % 16].append(mask(q))

@lru_cache(None)
def buckets(h):
    out = []
    for bucket in eight:
        rep, B = None, {}
        for v in bucket:
            if v & h:
                continue
            if rep is None:
                rep = v
            else:
                impose(B, rep ^ v)
        out.append((rep, tuple(B.values())))
    return out

def lift_kernel(h, g):
    left, right = buckets(h), buckets(g)
    B = {}
    for s, (a, U) in enumerate(left):
        b, V = right[-s % 16]
        if a is None or b is None:
            continue
        impose(B, a | (b << 16))
        for v in U:
            impose(B, v)
        for v in V:
            impose(B, v << 16)
    occupied = 0xffffffff ^ (h | (g << 16))
    K = [0]
    for i in range(32):
        if not (occupied >> i & 1):
            continue
        if i not in B:
            K += [v | (1 << i) for v in K]
        else:
            K = [v | (((v & B[i]).bit_count() % 2) << i) for v in K]
    assert len(K) == 1 << (27-len(B))
    assert all(not ((v & eq).bit_count() % 2) for v in K for eq in B.values())
    # Adding a_r+s*x to z is the global affine bijection
    # (x,y)->(x,y+8*(a_0+(a_1-a_0)*y+s*x)).
    shifts = {occupied & ((65535*a) ^ (0xffff0000*b) ^ (0xaaaaaaaa*c))
              for a in (0, 1) for b in (0, 1) for c in (0, 1)}
    assert len(shifts) == 8 and shifts <= set(K)
    reps = [v for v in K if v == min(v ^ t for t in shifts)]
    assert len(reps)*len(shifts) == len(K)
    return len(B), occupied, reps, len(shifts)

def add(p, q):
    return ((p+q) & 15) | (((p & 240)+(q & 240)) & 240)

ADD = [[add(p, q) for q in range(256)] for p in range(256)]
NEG = [((-p) & 15) | ((-(p & 240)) & 240) for p in range(256)]
assert all(ADD[p][NEG[p]] == 0 for p in range(256))

def coords(p):
    return (p % 16, p // 16)

# Independent meet-in-the-middle certificate, invoked only for a survivor.
def independent_D16(points):
    def half(P):
        out = []
        for j in range(min(16, len(P))+1):
            C = Counter()
            for T in combinations(P, j):
                C[sum(x for x, y in T) % 16, sum(y for x, y in T) % 16] += 1
            out.append(C)
        return out
    L, R = half(points[:16]), half(points[16:])
    return sum(n*R[16-j][-x % 16, -y % 16]
               for j, C in enumerate(L) for (x, y), n in C.items())

witness = None
def extensions(core):
    global witness
    D = np.zeros((17, 16, 16), dtype=np.int64)
    D[0, 0, 0] = 1
    for p in core:
        x, y = coords(p)
        D[1:] += np.roll(D[:-1], (y, x), axis=(1, 2))
    assert len(set(core)) == 27 and D[16, 0, 0] == 0
    assert D.sum(axis=(1, 2)).tolist() == [comb(27, j) for j in range(17)]
    bad = [None] + [(D[16-j].ravel()[NEG] != 0).tolist() for j in range(1, 7)]
    old = set(core)
    P = [p for p in range(256) if p not in old and not bad[1][p]]
    graph = [0]*len(P)
    for i, p in enumerate(P):
        for j in range(i+1, len(P)):
            if not bad[2][ADD[p][P[j]]]:
                graph[i] |= 1 << j
    wins = [1]+[0]*6
    rejected = [0]*7

    def dfs(chosen, pool, sums):
        global witness
        while pool:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            p = P[i]
            k = len(chosen)+1
            new = [(j+1, ADD[p][s]) for j, s in sums]
            # Older subsets already passed; singletons and pairs passed the graph.
            if any(j >= 3 and bad[j][s] for j, s in new):
                rejected[k] += 1
                continue
            wins[k] += 1
            if k == 6:
                if witness is None:
                    W = list(map(coords, core + chosen + [p]))
                    assert len(set(W)) == 33
                    d = independent_D16(W)
                    print("33-point survivor:", W, "independent D16(0):", d, flush=True)
                    assert d == 0
                    witness = W
            elif pool & graph[i]:
                dfs(chosen+[p], pool & graph[i], sums+new)

    dfs([], (1 << len(P))-1, [(0, 0)])
    return wins, rejected

rank_masks, rank_orbits, five_hist = Counter(), Counter(), Counter()
totals, rejects = [0]*7, [0]*7
processed = 0
for h, g, w in manifest:
    rank, occ, reps, shift_weight = lift_kernel(h, g)
    rank_masks[rank] += w
    rank_orbits[rank] += 1
    for z in reps:
        core = [(i % 16) + 16*(i//16 + 8*((z >> i) & 1))
                for i in range(32) if occ >> i & 1]
        wins, rejected = extensions(core)
        processed += 1
        weight = w*shift_weight
        five_hist[wins[5]] += weight
        for k in range(7):
            totals[k] += weight*wins[k]
            rejects[k] += weight*rejected[k]
assert totals[0] == sum(w*(1 << (27-r)) for r, w in rank_masks.items())
print("rank: labeled masks", sorted(rank_masks.items()))
print("rank: mask orbits", sorted(rank_orbits.items()))
print("lift representatives searched:", processed)
print("labeled (core, unordered avoiding extension) counts, sizes 0..6:", totals)
print("labeled candidate branches rejected after pair tests, sizes 0..6:", rejects)
print("number of avoiding five-extensions per core: labeled core count", sorted(five_hist.items()))
print("six-extension witness:", witness)
```
