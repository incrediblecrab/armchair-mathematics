```python
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

def chains(h, mask):
    count = 1
    while mask:
        j = mask.bit_length()
        count *= comb(h, j)
        h = j
        mask ^= 1 << (j - 1)
    return count

def gamma(r, flags):
    top = 1 << (r - 2)
    beta = flags.copy()
    for i in range(r - 1):
        bit = 1 << i
        for m in range(2 * top):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0, 0, 0]
    for s in range(top):
        if not (s & (s >> 1)):
            g[s.bit_count()] += beta[(2 * top - 1) ^ s]
    return tuple(g)

def expand(r, g):
    return tuple(sum(v * comb(r - 1 - 2*j, i-j)
                     for j, v in enumerate(g) if 0 <= i-j <= r-1-2*j)
                 for i in range(r))

def uniform_independent(r, n):
    # Proposition 6.9, with Eulerian numbers counted directly.
    p = [comb(n-1, r-1)] + [0] * (r-1)
    for j in range(r-1):
        w = comb(n, j) * comb(n-j-1, r-j-1)
        for perm in permutations(range(j)):
            des = sum(a > b for a, b in zip(perm, perm[1:]))
            for i in range(1, r-j):
                p[des+i] += w
    return tuple(p)

for r in (5, 6):
    top = 1 << (r-2)
    uniform, correction = {}, {}
    for h in range(r, 25):
        uniform[h] = gamma(r, [chains(h, m) for m in range(2*top)])
        correction[h] = gamma(r, [
            chains(h, m ^ top) - comb(h, r-1)*chains(r-1, m ^ top)
            if m & top else 0 for m in range(2*top)])
        assert expand(r, uniform[h]) == uniform_independent(r, h)
        assert correction[h] == tuple(-v for v in uniform[h])

    total = grids = negative = zero = 0
    steps = [0, 0, 0]  # decreasing, equal, increasing normalized discriminant
    best, best_count, witness = None, 0, None
    by_n = {}
    for n in range(r+1, 25):
        by_penultimate = [[0]*n for _ in range(n)]
        for R in combinations(range(n), r):
            by_penultimate[R[-2]][sum(R) % n] += 1
        counts = [0]*n
        for s in range(n-1, r-1, -1):
            # At least two elements lie outside B iff R[-2] >= s.
            counts = [v+w for v, w in zip(counts, by_penultimate[s])]
            assert sum(counts) == comb(n,r) - comb(s,r) - (n-s)*comb(s,r-1)
            K = max(counts)
            residue = counts.index(K)
            a, b, c = (u+v for u, v in zip(uniform[n], correction[s]))
            da, db, dc = correction[r]
            prev = None
            grids += 1
            for k in range(K+1):
                assert min(a,b,c) > 0
                D = b*b - 4*a*c
                q = Fraction(D, a*a)
                total += 1
                negative += D < 0
                zero += D == 0
                if prev is not None:
                    steps[1 + (q > prev) - (q < prev)] += 1
                prev = q
                if best is None or q < best:
                    best, best_count = q, 0
                    witness = (r,n,s,k,residue,K,(a,b,c),D,expand(r,(a,b,c)))
                if q == best:
                    best_count += 1
                if n not in by_n or q < by_n[n][0]:
                    by_n[n] = (q,s,k)
                a, b, c = a+da, b+db, c+dc

    print("rank",r,"(n,s) grids",grids,"integer cases",total,
          "negative",negative,"zero",zero)
    print("minimum D/a^2",best,"ties",best_count)
    print("(r,n,s,k,residue,K,gamma,D,H* ascending)",witness)
    print("per-k steps (decrease,equal,increase)",steps,
          "gamma change per added r-block",correction[r])
    print("per-n minima strictly decreasing:",
          all(by_n[n][0] < by_n[n-1][0] for n in range(r+2,25)))
    for n in (r+1,12,18,24):
        print("n",n,"(min D/a^2,s,k)",by_n[n])
```
