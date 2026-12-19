```python
from math import gcd, isqrt, prod
from functools import lru_cache
from collections import Counter
from sympy import factorint, primerange

# Opposite switches. Exchanging the two pairs lets us take U=x>V.
W = 56
F = [(k, l, k*l) for k in range(1, W+1) for l in range(1, W//k+1)]
pp = {n: int(next(iter(f))) for n in range(2, W+1)
      if len(f := factorint(n)) == 1}
primes = list(primerange(2, 128))
stats = Counter()
windows = set()

def check_seed(U, V, P, C, k1, l1, k2, l2, H):
    T = U*V*P*C
    c = 2 if T % 2 == 0 else 1
    q = c*c*T
    doubled = [c*abs(U*P*k1 - V*C*l1), c*(U*P*k1 + V*C*l1),
               c*abs(V*P*k2 - U*C*l2), c*(V*P*k2 + U*C*l2)]
    if any(t % 2 for t in doubled):
        return
    roots = [t//2 for t in doubled]
    if gcd(roots[0], q) != 1:
        return
    s = [r*r for r in roots]
    assert s[2]-s[0] == H*q
    assert s[1]-s[0] == k1*l1*q and s[3]-s[2] == k2*l2*q
    low, high = min(s), max(s)
    span, rem = divmod(high-low, q)
    assert rem == 0 and span <= W
    for j in range(W-span+1):
        windows.add((q, low-j*q))

for U, pu in pp.items():
    for V, pv in pp.items():
        if V >= U or pu == pv:
            continue
        stats["power_pairs"] += 1
        # The eight retained powers have distinct bases, avoid pu,pv,
        # and are strictly larger than U. Compute their least possible product.
        least = []
        for p in primes:
            if p not in (pu, pv):
                t = p
                while t <= U:
                    t *= p
                least.append(t)
        small = sorted(least)[:8]
        assert len(small) == 8 and small[-1] < 128
        B = prod(small)

        # If precisely one coefficient vanishes, its linear equation,
        # gcd(P,C)=1 and gcd(PC,UV)=1 give PC <= 2|K|(56U)^2.
        # Both zero implies identical pairs or no solution.
        assert B > 220*(W*U)**2
        if B > (W*U)**4:
            continue
        stats["power_pairs_passing_size"] += 1

        @lru_cache(None)
        def eligible(n):
            return tuple((int(p), int(e)) for p, e in factorint(n).items()
                         if p not in (pu, pv) and p**e > U)

        @lru_cache(None)
        def choices(f):
            out = [(1, 0)]
            for p, e in f:
                powers = [p**i for i in range(1, e+1) if p**i > U]
                out += [(d*t, count+1) for d, count in out for t in powers]
            return out

        for k1, l1, g1 in F:
            for k2, l2, g2 in F:
                A = (V*k2)**2 - (U*k1)**2
                D = (U*l2)**2 - (V*l1)**2
                if abs(A*D) < B:
                    continue
                stats["coefficient_pairs_passing_size"] += 1
                ca, pd = eligible(abs(A)), eligible(abs(D))
                if len({p for p, _ in ca+pd}) < 8:
                    continue
                stats["coefficient_pairs_passing_prime_union"] += 1
                for C, nc in choices(ca):
                    for P, np in choices(pd):
                        if nc+np != 8 or gcd(C, P) != 1:
                            continue
                        stats["divisor_candidates"] += 1
                        K, rem = divmod(A*P*P + D*C*C, 2*U*V*P*C)
                        if rem:
                            continue
                        H, rem = divmod(K-g2+g1, 2)
                        if rem or not g1-W <= H <= W-g2:
                            continue
                        stats["admissible_ratios"] += 1
                        check_seed(U, V, P, C, k1, l1, k2, l2, H)
        eligible.cache_clear()
        choices.cache_clear()

def hits(q, a):
    return [i for i in range(W+1)
            if (v := a+i*q) >= 0 and isqrt(v)**2 == v]

bench = hits(24, 1)
print("benchmark", bench, "next term square:", isqrt(1+57*24)**2 == 1+57*24)
print("opposite-switch counts", sorted(stats.items()))
print("seeded windows", len(windows))
hist = Counter()
for q, a in sorted(windows):
    ix = hits(q, a)
    hist[len(ix)] += 1
    if len(ix) >= 13:
        print("COUNTEREXAMPLE", q, a, ix, [isqrt(a+i*q) for i in ix])
        break
print("window hit histogram", sorted(hist.items()))
```
