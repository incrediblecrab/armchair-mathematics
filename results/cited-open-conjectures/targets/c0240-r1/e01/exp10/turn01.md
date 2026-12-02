```python
from itertools import combinations
from math import gcd
from fractions import Fraction
from collections import defaultdict

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def rot(x, s, m):
    return ((x << s) | (x >> (m - s))) & ((1 << m) - 1)

def covers_differences(x, m):
    return bool(x) and all(x & rot(x, z, m) for z in range(1, m // 2 + 1))

def vertical(v):
    for d in range(2, v):
        if d * (d - 1) + 1 < v:
            continue
        for tail in combinations(range(1, v), d - 1):
            D = 1 | mask(tail)
            if covers_differences(D, v):
                return D
    raise AssertionError(v)

def minimal_witnesses(m):
    # For T={s: A subset K+s, E subset (K union {0})+s},
    # the horizontal condition is precisely T-T=Q. Shrinking T to a
    # minimal difference cover can only enlarge the maximal allowed A,E.
    good = [covers_differences(x, m) for x in range(1 << m)]
    seen = set()
    for T in range(1, 1 << m):
        if T in seen or not good[T] or any(good[T ^ (1 << j)] for j in bits(T)):
            continue
        for u in range(1, m + 1):
            if gcd(u, m) == 1:
                U = mask((u * j) % m for j in bits(T))
                seen.update(rot(U, s, m) for s in range(m))
        yield T

def profile_count(m, A, E, v):
    # DP aggregates disjoint (multiple-hole, single-hole) profiles by
    # the exact set of generator translates that still admit them.
    allq = (1 << m) - 1
    dp = {allq: 1}
    multiple = (1 << v) - v - 1
    for x in range(m):
        ta = mask(t for t in range(m) if A >> ((x - t) % m) & 1)
        te = mask(t for t in range(m) if E >> ((x - t) % m) & 1)
        nxt = defaultdict(int)
        for live, count in dp.items():
            nxt[live] += count
            if live & te:
                nxt[live & te] += v * count
            if live & ta:
                nxt[live & ta] += multiple * count
        dp = nxt
    return sum(dp.values())

Ds = {v: vertical(v) for v in range(3, 17)}
print("Minimum vertical difference covers:", {v: list(bits(D)) for v, D in Ds.items()})
best = {}
examined = scored = 0

for m in range(1, 14):
    allq = (1 << m) - 1
    vs = [v for v in Ds if gcd(m, v) == 1]
    Ts = list(minimal_witnesses(m))
    for T in Ts:
        shifts = [rot(T, j, m) for j in range(m)]
        sums = [0] * (1 << (m - 1))
        # P=Q\(K union {0}); enumerate all P avoiding 0.
        for i in range(len(sums)):
            P = i << 1
            if i:
                b = i & -i
                sums[i] = sums[i ^ b] | shifts[b.bit_length()]
            PT = sums[i]
            E = allq ^ PT
            A = E & ~T
            k = m - 1 - P.bit_count()
            a, r = A.bit_count(), (E ^ A).bit_count()
            for v in vs:
                d = Ds[v].bit_count()
                bsize = (m - k) * v - d
                den = 1 << (v * k + d)
                key = (m == 1, bool(P), bsize >= 4)
                oldn, oldd = best[key][:2] if key in best else (0, 1)
                # The empty omission occurs in every generator translate.
                upper = 1 + m * (((1 << (v * a)) * (v + 1)**r) - 1)
                examined += 1
                if upper * oldd <= oldn * den:
                    continue
                num = profile_count(m, A, E, v)
                scored += 1
                if num * oldd > oldn * den:
                    best[key] = (num, den, m, v, P, T, A, E, bsize)
                if num > den:
                    K = allq ^ (P | 1)
                    witnesses = [
                        next(s for s in range(m)
                             if not ((A | rot(A, z, m)) & ~rot(K, s, m))
                             and not ((E | rot(E, z, m)) & ~rot(K | 1, s, m)))
                        for z in range(m)
                    ]
                    print("STRICT WIN", m, v, "K,A,E,D =", *map(lambda x: list(bits(x)),
                          (K, A, E, Ds[v])), "s(z) =", witnesses,
                          "|B|, count, threshold =", bsize, num, den, flush=True)
                    raise SystemExit
    print("m =", m, "minimal affine witness classes =", len(Ts), flush=True)

print("Parameter cases =", examined, "exact profile sums after upper-bound pruning =", scored)
for key, (num, den, m, v, P, T, A, E, bsize) in sorted(best.items()):
    print("(m=1, P nonempty, |B|>=4) =", key, "best ratio =", Fraction(num, den),
          "count/threshold =", (num, den), "m,v,|B| =", (m, v, bsize),
          "P,T,A,E =", [list(bits(x)) for x in (P, T, A, E)])
T = mask([0, 1, 3])
print("Horizontal Fano check: count, threshold =",
      profile_count(7, 127 ^ T, 127, 3), 1 << 20)
```
