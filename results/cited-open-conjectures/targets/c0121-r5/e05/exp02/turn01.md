```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, prod
from random import Random

def test(powers):
    a, b, c, d = powers
    N = sum(powers)
    eta = (b, c, 0, c+d, 0, d, b, a)
    fac = [factorial(i) for i in range(N+1)]

    def fan(alpha):
        rho = [h-x for h, x in zip(eta, alpha)]
        k = [N-sum(rho[1::2])]
        for r in rho:
            k.append(r-k[-1])
        if min(k) < 0 or k[8] != 0:
            return 0
        hs = (a-k[0]-k[7], k[2]+k[3]-c, k[4]+k[5]-d)
        if min(hs) < 0:
            return 0
        num = fac[a]
        for h, p in zip(hs, (b,c,d)):
            num *= fac[h+p] // fac[h]
        result, rem = divmod(num, prod(fac[i] for i in k))
        assert not rem
        return result

    # Enumerate blocks, not individual rows, of supp((x3+x5) F_1).
    # In F_1, k4+k5=m. At fixed other k's, k4 occupies [lo,hi].
    # Adding e3 or e5 produces the union [lo,hi+1] when parametrized
    # as alpha(k)+e3. Distinct block/index pairs give distinct beta.
    m = c+d-1
    ends, blocks, size = [], [], 0
    for u in range(a+1):
        for v in range(a-u+1):
            S = a+b+1-u-v
            for k2 in range(S+1):
                for k3 in range(S-k2+1):
                    for k6 in range(S-k2-k3+1):
                        k7 = S-k2-k3-k6
                        lo, hi = max(0,c-k3), m-max(0,d-k6)
                        if lo <= hi:
                            size += hi-lo+2
                            ends.append(size)
                            blocks.append((u,k2,k3,k6,k7,v,lo))

    rng = Random(20261203 + 1000*a + 100*b + 10*c + d)
    sample = rng.sample(range(size), min(size,512))
    stats = Counter(support=size, sampled=len(sample))
    best = None
    hits = []
    for rank in sample:
        i = bisect_right(ends,rank)
        u,k2,k3,k6,k7,v,lo = blocks[i]
        t = lo + rank - (ends[i-1] if i else 0)
        k = (u,k2,k3,t,m-t,k6,k7,v,0)
        x = [eta[j]-k[j]-k[j+1] for j in range(8)]
        x[2] += 1
        assert x[3] == 1
        x[2] -= 1
        L = fan(x)
        x[2] += 1
        x[4] -= 1
        L += fan(x)
        x[4] += 1
        assert L > 0
        x[3] = 0
        C = fan(x)
        beta = tuple(x[:3]+x[4:])

        # F_-1=E Q. On the fixed line x3+x5 exponent sum = H in Q,
        # F_-1(j,H+1-j) = Q(j-1,H+1-j) + Q(j,H-j).
        # The numerator's x3 exponents are in [-N,0], so Q vanishes
        # below -N and at/above 0. Check the terminal remainder as well.
        j0, H = x[2], x[2]+x[4]
        R = prev = 0
        x[3] = -1
        for j in range(-N,1):
            x[2], x[4] = j,H+1-j
            prev = fan(x)-prev
            assert prev >= 0
            if j == j0:
                R = prev
        assert prev == 0
        if not R:
            continue
        stats["positive_flanks"] += 1
        stats["equal"] += (C*C == L*R)
        stats["lc_fail"] += (C*C < L*R)
        stats["valley"] += (C < min(L,R))
        witness = (powers,beta,(L,C,R))
        if C*C < L*R:
            hits.append(witness)
        if C:
            ratio = Fraction(L*R,C*C)
            if best is None or ratio > best[0]:
                best = (ratio,witness)
    return stats,best,hits

total = Counter()
best = None
by_a = {}
bad = []
flank_counts = []
for p in product((2,5,9),repeat=4):
    st,peak,hits = test(p)
    total.update(st)
    flank_counts.append(st["positive_flanks"])
    if peak is not None:
        if best is None or peak[0] > best[0]:
            best = peak
        by_a[p[0]] = max(by_a.get(p[0],Fraction(0)),peak[0])
    bad.extend(hits[:2])
print("81 tuples; summed counts:", dict(total))
print("positive-flank rows per tuple: min/max", min(flank_counts),max(flank_counts))
print("max sampled LR/C^2 by a:", {k:str(v) for k,v in by_a.items()})
print("global maximum and (powers,beta in x1,x2,x3,x5,x6,x7,x8 order,(L,C,R)):",best)
print("failing witnesses, if any:",bad[:8])
```
