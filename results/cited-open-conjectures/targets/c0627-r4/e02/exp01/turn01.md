```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
import numpy as np

def cube_catalog(q):
    catalog, full = {}, {}
    for d in (2, 3, 4):
        V = 1 << d
        maps = []
        for p in permutations(range(d)):
            perm = [sum(((v >> i) & 1) << p[i] for i in range(d)) for v in range(V)]
            maps.extend(tuple(x ^ f for x in perm) for f in range(V))
        for t in range(4):
            seen, profiles = set(), Counter()
            raw = 0
            for rem in combinations_with_replacement(range(V), t):
                if max(Counter(rem).values(), default=0) >= q:
                    continue
                raw += 1
                if rem in seen:
                    continue
                seen.update(tuple(sorted(f[v] for v in rem)) for f in maps)
                L = (q-1)*V - t
                F = np.zeros((L+1,) + (q,)*d, dtype=np.uint64)
                F[(0,)*(d+1)] = 1
                n = 0
                for v in range(V):
                    axes = tuple(i+1 for i in range(d) if (v >> i) & 1)
                    for _ in range(q-1-rem.count(v)):
                        old = F[:n+1]
                        add = np.roll(old, (1,)*len(axes), axis=axes) if axes else old.copy()
                        F[1:n+2] += add
                        n += 1
                # All indexed subsets combined number at most 2^48.
                assert n == L and int(F.sum()) == 1 << L
                counts = tuple(map(int, F[(slice(None, None, q),) + (0,)*d]))
                A = sum(1 << j for j, c in enumerate(counts) if c)
                assert A & 1 and not A & 2
                profiles[hex(A)] += 1
                key = (d, A)
                if key not in catalog or L > catalog[key][0]:
                    catalog[key] = (L, rem)
                if not rem:
                    full[d] = counts
            assert len(seen) == raw
            print("cube q,d,deleted,raw,orbits, spectrum-mask:orbit-count",
                  q, d, t, raw, sum(profiles.values()), dict(profiles))
    return [(d, A, L, rem) for (d, A), (L, rem) in catalog.items()], full

@lru_cache(None)
def minkowski(A, B):
    out = 0
    while B:
        bit = B & -B
        out |= A << (bit.bit_length()-1)
        B -= bit
    return out

@lru_cache(None)
def saturation(A):
    js = [i for i in range(A.bit_length()) if A >> i & 1]
    return max((y-x-1 for x, y in zip(js, js[1:])), default=0)

def first_missing(A, r):
    z = (A >> r) + 1
    return r + (z & -z).bit_length() - 1

def certify_hit(q, r, k, blocks, singleton):
    # Independent verifier: count indexed complements by grouped binomial DP.
    caps = [[q-1-rem.count(v) for v in range(1 << d)] for d, rem in blocks]
    if singleton:
        caps.append([singleton])
    T = k*q + r*(q-1)
    left = T
    for cs in caps:
        for i, c in enumerate(cs):
            cs[i] = min(c, left)
            left -= cs[i]
    assert left == 0
    omitted = T-k*q
    joined = {0: 1}
    for cs in caps:
        d = len(cs).bit_length()-1
        total = tuple(sum(c*((v >> i) & 1) for v, c in enumerate(cs)) % q
                      for i in range(d))
        dp = {(0, (0,)*d): 1}
        for v, c in enumerate(cs):
            if not c:
                continue
            nxt = defaultdict(int)
            for (s, u), ways in dp.items():
                for j in range(min(c, omitted-s)+1):
                    w = tuple((x+j*((v >> i) & 1)) % q for i, x in enumerate(u))
                    nxt[s+j, w] += ways*comb(c, j)
            dp = nxt
        nxt = defaultdict(int)
        for j in range(sum(cs) % q, min(sum(cs), omitted)+1, q):
            c = dp.get((j, total), 0)
            for i, ways in joined.items():
                if i+j <= omitted and c:
                    nxt[i+j] += c*ways
        joined = nxt
    N = joined.get(omitted, 0)
    print("HIT q,r,k,T,indexed N =", q, r, k, T, N,
          "truncated capacities by vertex in binary integer order; tags 0,e1,...:", caps)
    assert N == 0

def search(q):
    types, full = cube_catalog(q)
    r2, L2 = 9, 32*(q-1)
    k2 = (L2-r2*(q-1))//q
    C = full[4]
    print("two full d=4 cubes: q,r,k,L,indexed N =", q, r2, k2, L2,
          sum(c*C[k2-j] for j, c in enumerate(C) if 0 <= k2-j < len(C)))

    best = {}
    def check(A, r, L, ids, n):
        k = first_missing(A, r)
        deficit = k*q + r*(q-1) - L
        for kind in (("all", "interior") if k < A.bit_length() else ("all",)):
            key = ("singleton" if n else "plain", kind)
            if key not in best or deficit < best[key][0]:
                best[key] = (deficit, r, k, L,
                             tuple((types[i][0], types[i][3]) for i in ids), n)
        if deficit <= 0:
            certify_hit(q, r, k, [(types[i][0], types[i][3]) for i in ids], n)
            return True
        return False

    # For equal (number of cubes, sum of dimensions, spectrum), shorter L
    # can never expose a target not tested by the longest representative.
    states = {(0, 1): (0, ())}
    for m in range(1, 9):
        nxt = {}
        for (D, A), (L, ids) in states.items():
            for i, (d, B, l, rem) in enumerate(types):
                key = D+d, minkowski(A, B)
                if key not in nxt or L+l > nxt[key][0]:
                    nxt[key] = L+l, ids+(i,)
        states = nxt
        targets = pad_reps = 0
        for (D, A), (L, ids) in states.items():
            r = D+m-1
            targets += max(0, (L-r*(q-1))//q-r+1)
            if check(A, r, L, ids, 0):
                return
            # Singleton size aq+b gives [0,a]; b=q-1 dominates every b.
            r += 1
            g, h = saturation(A), A.bit_length()-1
            B = A
            for a in range(g):
                n = a*q+q-1
                pad_reps += 1
                if check(B, r, L+n, ids, n):
                    return
                B |= B << 1
            assert B == (1 << (h+g+1))-1
            # At a>=g the first missing k>=r is max(r,h+a+1).
            # Its length deficit is minimized once h+a+1>=r, then constant.
            a = max(g, r-h-1)
            n = a*q+q-1
            pad_reps += 1
            if check((1 << (h+a+1))-1, r, L+n, ids, n):
                return
        print("join q,cubes,maximal states,plain eligible k checks,pad representatives =",
              q, m, len(states), targets, pad_reps)
    print("NO HIT q =", q,
          "nearest misses (T-L,r,k,L,(d,deleted vertex indices) per cube,singleton size):", best)

for q in (3, 4):
    search(q)
```
