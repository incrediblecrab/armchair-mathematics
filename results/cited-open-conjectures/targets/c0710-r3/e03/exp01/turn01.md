```python
from fractions import Fraction as F
from functools import cache
from collections import Counter
from math import gcd, isqrt
from shutil import which
from importlib.util import find_spec
from time import monotonic

print("Rank tools:", {s: which(s) for s in ("gp", "mwrank", "sage")},
      "cypari2:", find_spec("cypari2") is not None, flush=True)

def square(z):
    return z >= 0 and isqrt(z)**2 == z

benchmark = [n for n in range(211) if square(1 + 24*n)]
b = {m: benchmark[m-1] for m in range(13, 25)}
assert b[24] == 210
print("Benchmark indices b_m:", b)

# Bit k represents n=k-209. These sieves only discard proven nonsquares.
full = (1 << 419) - 1
mods = (64, 63, 65, 11, 17, 19, 23, 29, 31)
qr = {p: {k*k % p for k in range(p)} for p in mods}
tile = {p: ((1 << (p*((419+p-1)//p))) - 1)//((1 << p)-1) for p in mods}

@cache
def residue_mask(p, start, step):
    bits = 0
    for k in range(p):
        if (start + k*step) % p in qr[p]:
            bits |= 1 << k
    return (bits*tile[p]) & full

def hits(u, v):
    q = u*v
    start = v*v - 209*q
    mask = full
    for p in mods:
        mask &= residue_mask(p, start % p, q % p)
    out = []
    while mask:
        bit = mask & -mask
        k = bit.bit_length()-1
        if square(start + k*q):
            out.append(k-209)
        mask ^= bit
    return tuple(out)

def neg(P):
    return None if P is None else (P[0], -P[1])

def seed_points(i, j, d):
    # E: y²=x(x+A)(x+B); x=ij+ijd*lambda.
    # At P0 the three factors are ij,id,jd. Adding 2R preserves
    # their square classes, so x(P0+2R) gives the required seed.
    A, B, C = i*(d-j), j*(d-i), i*j*d
    P0 = (i*j, C)

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x, y = P
        z, w = Q
        if x == z:
            if y == -w:
                return None
            s = F(3*x*x + 2*(A+B)*x + A*B, 2*y)
        else:
            s = F(w-y, z-x)
        h = s*s - A-B-x-z
        return h, s*(x-h)-y

    tors = [None, (0, 0), (-A, 0), (-B, 0)]

    def adjoin(P):
        old = tuple(tors)
        R = P
        while R not in old:
            tors.extend(add(T, R) for T in old)
            assert len(tors) <= 16
            R = add(R, P)

    # Full rational 2-torsion is visible. Test for orders 4 and 8 by
    # halving, and for order 3 using its division polynomial.
    if square(A) and square(B):
        x = isqrt(A)*isqrt(B)
        P4 = x, x*(isqrt(A)+isqrt(B))
        assert add(P4, P4) == (0, 0)
        adjoin(P4)
        if all(square(t) for t in (x, x+A, x+B)):
            r, s, t = map(isqrt, (x, x+A, x+B))
            h = r*s+s*t+t*r
            P8 = x+h, (r+s+t)*h-P4[1]
            assert add(P8, P8) == P4
            adjoin(P8)

    def psi3(x):
        return 3*x**4 + 4*(A+B)*x**3 + 6*A*B*x*x - (A*B)**2

    # A real point of order 3 is on the identity component (x>0).
    # Its rational x has square denominator dividing 3, hence is integral.
    lo, hi = 0, B
    while hi-lo > 1:
        mid = (lo+hi)//2
        if psi3(mid) < 0:
            lo = mid
        else:
            hi = mid
    if psi3(hi) == 0:
        yy = hi*(hi+A)*(hi+B)
        if square(yy):
            P3 = hi, isqrt(yy)
            assert add(add(P3, P3), P3) is None
            adjoin(P3)

    def generator_candidates():
        yield P0
        for t in range(1, 5):
            tt = t*t
            for h in range(1, 513):
                if gcd(h, t) == 1:
                    yy = h*(h+A*tt)*(h+B*tt)
                    if square(yy):
                        yield F(h, tt), F(isqrt(yy), t*tt)

    # These are subgroup generators, not a claimed Mordell-Weil basis.
    gens, covered = [], set(tors)
    for P in generator_candidates():
        if P in covered:
            continue
        gens.append(P)
        if len(gens) == 2:
            break
        R = None
        for k in range(1, 9):
            R = add(R, P)
            for T in tors:
                S = add(T, R)
                covered.update((S, neg(S)))

    pts = {add(P0, add(T, T)) for T in tors}
    radius = 6 if len(gens) == 1 else 3
    for G in gens:
        step = add(G, G)
        R, offsets = None, [None]
        for k in range(radius):
            R = add(R, step)
            offsets.extend((R, neg(R)))
        pts = {add(P, D) for P in pts for D in offsets}

    lambdas = {F(P[0]-i*j, C) for P in pts if P is not None and P[0] > i*j}
    return len(tors), len(gens), lambdas

seeds = [(i, j, d) for d in range(3, 30)
         for i in range(1, d-1) for j in range(i+1, d)]
assert len(seeds) == 3654
seen = set()
tors_sizes, generator_counts, kinds = Counter(), Counter(), Counter()
min_gap, peak = {}, {}
max_bits = [0, 0]
started = monotonic()

for run in range(48):
    batch = seeds[len(seeds)*run//48:len(seeds)*(run+1)//48]
    for i, j, d in batch:
        ts, ng, lambdas = seed_points(i, j, d)
        tors_sizes[ts] += 1
        generator_counts[ng] += 1
        for lam in sorted(lambdas):
            if lam in seen:
                continue
            seen.add(lam)
            u, v = lam.numerator, lam.denominator
            H = hits(u, v)
            assert {0, i, j, d}.issubset(H), ((i, j, d), lam, H)
            kind = "benchmark translate" if u == 24 and square(v) else "other"
            kinds[kind] += 1
            max_bits = [max(max_bits[0], u.bit_length()), max(max_bits[1], v.bit_length())]

            left = 0
            for right, n in enumerate(H):
                while n-H[left] >= 210:
                    left += 1
                score = (right-left+1, H[left]-n)
                if kind not in peak or score > peak[kind][0]:
                    peak[kind] = score, (i,j,d), (u,v), H[left:right+1]

            for m, N in b.items():
                if len(H) < m:
                    break
                W, L = min((H[k+m-1]-H[k], H[k]) for k in range(len(H)-m+1))
                if W < N:
                    a, q = v*v+L*u*v, u*v
                    actual = [(k, isqrt(a+k*q)) for k in range(N) if square(a+k*q)]
                    ref = [k for k in range(N) if square(1+24*k)]
                    assert len(actual) >= m and len(ref) == m-1
                    print("COUNTEREXAMPLE:", dict(seed=(i,j,d), u=u, v=v, L=L,
                          a=a, q=q, N=N, span=W, indices_and_roots=actual,
                          benchmark_indices=ref), flush=True)
                    raise SystemExit
                key = kind, m
                if key not in min_gap or W-N < min_gap[key][0]:
                    min_gap[key] = (W-N, (i,j,d), (u,v), L, W)

    if (run+1) % 8 == 0:
        print("Batches:", run+1, "last seed:", batch[-1], "distinct positive lambda:",
              len(seen), "seconds:", round(monotonic()-started, 1), flush=True)

print("Seeds by torsion size:", sorted(tors_sizes.items()))
print("Seeds by retained generator count:", sorted(generator_counts.items()))
print("Distinct positive lambda by kind:", dict(kinds), "max numerator/denominator bits:", max_bits)
print("Generator limits: P0 then x=h/t², 1<=h<=512, 1<=t<=4; at most two generators;",
      "coefficient radius 6 for one or 3 for two; full torsion; no output height cutoff.")
for kind in sorted(kinds):
    print(kind, "largest cluster in 210 terms: ((count,-span),seed,(u,v),indices)", peak[kind])
    print(kind, "minimum W-b_m for m=13..24 (None: fewer than m hits in scan):",
          [min_gap.get((kind,m), (None,))[0] for m in b])
    rows = [(row[0], m, row[1:]) for (k,m), row in min_gap.items() if k == kind]
    if rows:
        print(kind, "closest (gap,m,(seed,(u,v),L,W)):", min(rows))
print("No strict win in the generated point set.")
```
