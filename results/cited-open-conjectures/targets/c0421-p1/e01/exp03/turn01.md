```python
from fractions import Fraction
from math import comb, gcd, isqrt, prod
import numpy as np
from sympy import primerange

def class_number(D):
    # Reduced primitive forms (a,b,d), counting both signs of b off the boundary.
    assert D < 0 and D % 4 == 0
    h = 0
    for a in range(1, isqrt((-D) // 3) + 1):
        for b in range(0, a + 1, 2):
            d, rem = divmod(b*b - D, 4*a)
            if rem == 0 and a <= d and gcd(a, b, d) == 1:
                h += 1 if b == 0 or b == a or a == d else 2
    return h

primes = [p for p in primerange(54, 80001) if p % 24 == 7]
classes = {p: (class_number(-8*p), class_number(-12*p)) for p in primes}

def predicted(p):
    h2, h3 = classes[p]
    assert (h2 - 4) % 4 == h3 % 4 == 0
    return (h2 - 4)//4, h3//4

def scores(p):
    k, s = predicted(p)
    return (min(Fraction(4*k, p-3), Fraction(4*s, p+1)),
            Fraction(2*(k+s), p-1))

selected = {p for p in primes if p <= 10000}
for lo, hi in [(10000, 20000), (20000, 40000), (40000, 80000)]:
    band = [p for p in primes if lo < p <= hi]
    # Stress both the weaker sector's coverage and total distinct CM coverage.
    champions = [max(band, key=lambda p: (scores(p)[i], -p)) for i in (0, 1)]
    selected.update(champions)
    print("class-number band, primes, weaker-sector champion, total champion:",
          (lo, hi), len(band), *champions)
print("class numbers computed:", len(primes), "full tests:", len(selected), flush=True)

def full_test(p):
    m, k, s = p//2, p//4, p//3
    sq = np.zeros(p, dtype=bool)
    t = np.arange(m+1, dtype=np.int64)
    sq[t*t % p] = True
    nr = np.flatnonzero(~sq)
    plus = sq[(1-nr) % p]
    coeff = [((2*r+1)*pow(r+1, -1, p)) % p for r in range(1, m)]
    stats, cm_roots, cover = [], [], []
    for c in (nr[plus], nr[~plus]):
        # Linear-factor representation of the sector gcd: first==0 means
        # (C-c) still divides G. A first zero removes that factor exactly once.
        old = np.ones(len(c), dtype=np.int64)
        cur = old.copy()
        first = np.zeros_like(c)
        hits = np.zeros_like(c)
        for r, A in enumerate(coeff, 1):
            lead = cur*c if r % 2 else cur
            old, cur = cur, (A*lead + (1-A)*old) % p
            zero = cur == 0
            hits += zero
            np.copyto(first, r+1, where=zero & (first == 0))
            if r+1 == k:
                zk = zero
            if r+1 == s:
                zs = zero
        live = c[first == 0]
        if len(live):
            w = int(live[0])
            a = b = product = 1
            for r, A in enumerate(coeff, 1):
                a, b = b, (A*b*(w if r % 2 else 1) + (1-A)*a) % p
                product = product*b % p
            assert pow(w, m, p) == p-1 and product != 0
            if p <= 127:
                # Independent check from the explicit Legendre coefficients.
                vals = [
                    pow(2, -r, p) * sum(
                        (-1)**j * comb(r,j) * comb(2*r-2*j,r)
                        * pow(w, r//2-j, p) for j in range(r//2+1)
                    ) % p for r in range(m+1)
                ]
                assert prod(vals) % p == product
            witness = (w, product)
        else:
            witness = None
            cover.extend(zip(c.tolist(), first.tolist()))
        stats.append(dict(n=len(c), k=int(zk.sum()), s=int(zs.sum()),
                          H=len(live), T=int(hits.sum()),
                          otherT=int(hits[~(zk | zs)].sum()), witness=witness))
        if p <= 127:
            cm_roots.append((c[zk].tolist(), c[zs].tolist()))
    u, v = stats
    if u["H"] + v["H"] == 0:
        print("COUNTEREXAMPLE p, complete sorted (nonresidue, vanishing row):",
              p, sorted(cover), flush=True)
        raise SystemExit
    observed = (u["k"], v["k"], u["s"], v["s"])
    K, S = predicted(p)
    assert (u["n"], v["n"]) == ((p-3)//4, (p+1)//4)
    if observed != (K, 0, 0, S):
        print("CM PREDICTION MISMATCH:", p, classes[p], observed, K, S)
    if p <= 127:
        print("small p, (h2,h3), sector (+,-) lists of (k-roots,s-roots), sector stats:",
              p, classes[p], cm_roots, stats)
    return stats

results = {p: full_test(p) for p in sorted(selected)}

def survivor_ratio(p):
    return Fraction(sum(v["H"] for v in results[p]), p//2)

def detail(p):
    print("p, class numbers, (+,-) stats:", p, classes[p], results[p])

for lo, hi in [(53, 1000), (1000, 5000), (5000, 10000), (10000, 80000)]:
    ps = [p for p in results if lo < p <= hi]
    if not ps:
        continue
    ranked = sorted(ps, key=survivor_ratio)
    totals = [tuple(sum(results[p][i][key] for p in ps)
                    for key in ("n", "k", "s", "H")) for i in (0, 1)]
    enough = sum(all(v["otherT"] >= v["n"]-v["k"]-v["s"] for v in results[p])
                 for p in ps)
    print("range, tested, sector totals (initial,k-hits,s-hits,survivors),",
          "primes with enough non-CM incidences in BOTH CM deficits:",
          (lo, hi), len(ps), totals, enough)
    print("min/median(order statistic)/max survivor fractions:",
          [(p, str(survivor_ratio(p))) for p in
           (ranked[0], ranked[len(ps)//2], ranked[-1])])

for p in sorted({min(results, key=survivor_ratio),
                 max(results, key=lambda p: scores(p)[0]),
                 max(results, key=lambda p: scores(p)[1])}
                | {p for p in results if p > 10000}):
    detail(p)
print("empty final sectors (+,-):",
      [sum(v[i]["H"] == 0 for v in results.values()) for i in (0, 1)])
```
