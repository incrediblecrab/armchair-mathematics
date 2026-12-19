```python
from math import comb, prod
import numpy as np

LIM = 256
NMIN = 8192  # N=n for weights; N=n-1 for jumps
ZMAX = 2 * LIM - 2

def ceildiv(x, y):
    return -(-x // y)

def cap(L, displacement):
    # If R(a,z,g) >= D0/D1, then
    # (1+(z-g)/(a+1))^g >= (1-g/L)^(-3) >= (L/(L-1))^(3g).
    # Thus a+1 <= cap(L,z-g).
    return displacement * (L - 1)**3 // (L**3 - (L - 1)**3)

# Reflect temporarily so the endpoint farthest from the center is on the left.
# Write it as r, with Z=N-2r. Then L <= Z <= 2L-h-1 <= ZMAX.
# Every selected index folds under k -> min(k,N-k) to some r+t.
# C(N,r+t)/C(N,r) has denominator factors r+1,...,r+t and numerator
# factors r+Z-t+1,...,r+Z. These are disjoint since 2t <= Z.
# No prime > max(256,Z-1) can cancel across the two intervals, or divide
# either D. This bounds all folded distances before the endpoint searches.
U = cap(LIM, ZMAX - 1) + ZMAX
lpf = np.zeros(U + 1, dtype=np.int32)
for p in range(2, U + 1):
    if lpf[p] == 0:
        lpf[p::p] = p

idx = np.arange(U + 1, dtype=np.int32)
width = [-1] * (ZMAX + 1)
row_count = 0
for Z in range(4, ZMAX + 1):
    low = ceildiv(NMIN - Z, 2)
    high = cap(min(LIM, Z), Z - 1) - 1
    if low > high:
        continue
    row_count += high - low + 1
    bad = lpf > max(LIM, Z - 1)
    right_run = np.minimum.accumulate(np.where(bad, idx, U + 1)[::-1])[::-1] - idx
    left_run = idx - np.maximum.accumulate(np.where(bad, idx, -1))
    w = np.minimum(right_run[low+1:high+2], left_run[low+Z:high+Z+1])
    width[Z] = min(Z // 2, int(w.max()))

T = max(width)
print("endpoint-bounded (r,Z) pairs:", row_count,
      "maximum permitted folded width:", T, flush=True)

def bits(low, high):
    low = max(low, 0)
    return (1 << (high + 1)) - (1 << low) if low <= high else 0

near = [bits(s - T, s + T) for s in range(2 * LIM + 1)]

def threshold(z, g, Douter, Dinner, L):
    lo, hi = -1, cap(L, z - g)
    while hi - lo > 1:
        a = (lo + hi) // 2
        if Dinner * comb(a + z, g) >= Douter * comb(a + g, g):
            lo = a
        else:
            hi = a
    return lo

def window_sums(n, K, jumps):
    m = n - 3
    if not jumps:
        return [sum((-1)**(k-s) * comb(m, k-s) for k in K if 0 <= k-s <= m)
                for s in range(4)]
    # F(k) = sum_i (-1)^i 1[k>K_i]. Use the exact alternating binomial tail.
    return [sum((-1)**(i+k-s+1) * comb(m-1, k-s)
                for i, k in enumerate(K) if 0 <= k-s < m) for s in range(4)]

def search(v):
    jumps = v == 2
    name = "five jumps" if jumps else "five selected weights"
    patterns = searched = zeros = eligible_zeros = 0
    hits = []
    min_a = ceildiv(NMIN - ZMAX, 2)
    for L in range(4*v, LIM+1, 2):
        before = patterns
        # Both endpoints have a,b >= min_a. Apply the same ratio bound
        # separately at each end to lower-bound z-g and (2L-z)-h.
        step = ceildiv((min_a+1) * (L**3 - (L-1)**3), (L-1)**3)
        base = 0
        for z in range(1, 2*L):
            Z = max(z, 2*L-z)
            if Z > ZMAX or width[Z] < 0:
                continue
            if ceildiv(NMIN-Z, 2) >= cap(L, Z-1):
                continue
            if abs(z-L) <= width[Z] or L <= width[Z]:
                base |= 1 << z

        for g in range(v, L-3*v+1, 2):
            for h in range(g, L-g-2*v+1, 2):
                # Gaps (g,d,e,h) <= their reversal lexicographically.
                last = L-g-h-v if h != g else (L-g-h)//2
                ds = range(v, last+1, 2)
                patterns += len(ds)
                mask = base & bits(g+step, 2*L-h-step)
                fixed = (0, g, L-h, L)
                # The folded distance for offsets x<y is
                # min(y-x, abs(z-x-y)); it must not exceed T.
                for j, y in enumerate(fixed):
                    for x in fixed[:j]:
                        if y-x > T:
                            mask &= near[x+y]
                if not mask:
                    continue
                for d in ds:
                    c = g+d
                    allowed = mask
                    for x in fixed:
                        if abs(c-x) > T:
                            allowed &= near[c+x]
                    if not allowed:
                        continue
                    searched += 1
                    S = (0, g, c, L-h, L)
                    D = [prod(abs(x-y) for y in S if y != x) for x in S]
                    lo = (allowed & -allowed).bit_length()-1
                    hi = allowed.bit_length()-1
                    while lo <= hi:
                        z = (lo+hi)//2
                        a = threshold(z, g, D[0], D[1], L)
                        B = threshold(2*L-z, h, D[4], D[3], L)
                        b = a+z-L
                        if b < B:
                            lo = z+1
                        elif b > B:
                            hi = z-1
                        else:
                            zeros += 1
                            N = 2*a+z
                            n = N+int(jumps)
                            if a >= 0 and b >= 0 and n > 8192 and (allowed >> z) & 1:
                                eligible_zeros += 1
                                K = tuple(a+x for x in S)
                                # Exact cross-products for all five binomial products,
                                # cancelling C(N,K[i]) and the common gap factorial.
                                if all(D[i+1]*comb(N-K[i], K[i+1]-K[i]) ==
                                       D[i]*comb(K[i+1], K[i+1]-K[i])
                                       for i in range(4)):
                                    assert len({comb(N,k)*di for k,di in zip(K,D)}) == 1
                                    W = window_sums(n, K, jumps)
                                    assert W == [0]*4
                                    hits.append((n, K, W))
                                    print("HIT:", name, "n =", n, "indices =", K,
                                          "F(0)=0 and toggle after each index" if jumps
                                          else "F=1 exactly at these indices",
                                          "windows =", W, flush=True)
                            break
        j = (L-4*v)//2
        fixed_by_reversal = 0 if j%2 else j//2+1
        assert patterns-before == (comb(j+3,3)+fixed_by_reversal)//2
    print(name, {"largest_fully_exhausted_span": LIM, "reflection_orbits": patterns,
                 "endpoint_searches": searched, "rounded_zeros": zeros,
                 "eligible_rounded_zeros": eligible_zeros, "exact_hits": hits}, flush=True)

search(1)
search(2)
```
