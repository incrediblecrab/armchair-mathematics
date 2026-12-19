```python
from itertools import product
from collections import Counter
from math import comb, gcd

def experiment(m):
    n = 4*m
    mask = (1 << (n*n)) - 1
    row_starts = mask // ((1 << n) - 1)
    wrap = [row_starts * (((1 << x)-1) << (n-x)) for x in range(n)]

    # Bit n*y+x means the residue (x,y) is attainable.
    def shift(bits, x, y):
        if x:
            t = bits & wrap[x]
            bits = ((bits ^ t) << x) | (t >> (n-x))
        if y:
            q = n*y
            bits = ((bits << q) & mask) | (bits >> (n*n-q))
        return bits

    def packet(hx, hy, dx, dy):
        opts = []
        for k in range(1, m+1):
            rs = range(m) if k < m else [comb(m, 2) % m]
            opts.append(tuple(((k*hx+r*dx) % n, (k*hy+r*dy) % n) for r in rs))
        return opts

    def extend(dp, opts):
        out = list(dp) + [0]*min(m, n+1-len(dp))
        for k, translations in enumerate(opts, 1):
            for i in range(min(len(dp), n+1-k)):
                bits = dp[i]
                z = out[i+k]
                for x, y in translations:
                    z |= shift(bits, x, y)
                out[i+k] = z
        return out

    # Check every claimed packet index-sum residue directly from distinct indices.
    for k in range(m+1):
        from itertools import combinations
        actual = {sum(I) % m for I in combinations(range(m), k)}
        assert actual == ({0} if k == 0 else
                          {comb(m, 2) % m} if k == m else set(range(m)))

    # b has period m/gcd(2,m) in the actual direction modulo 4m.
    pars = list(product(range(m), range(m//gcd(2,m))))
    opts = [[(packet(j, 4*a, 4, 8*b), packet(-j, 1-4*a, -4, -8*b))
             for a, b in pars] for j in range(4)]
    targets = [(u, v, 1 << (n*((-2-4*v) % n) + (-u) % n))
               for u in range(n) for v in range(m)]
    stats = Counter()
    misses_hist = Counter()
    first_bad = []

    def visit(j, dp, prefix):
        if j < 4:
            for par, (p, reflected) in zip(pars, opts[j]):
                visit(j+1, extend(extend(dp, p), reflected), prefix+(par,))
            return
        stats["cores"] += 1
        if dp[n] & 1:
            stats["zero_without_w"] += 1
            return
        stats["need_w"] += 1
        misses = [(u,v) for u,v,bit in targets if not dp[n-1] & bit]
        misses_hist[len(misses)] += 1
        stats["counterexamples"] += len(misses)
        if misses and not first_bad:
            first_bad.append((prefix, misses[0]))

    visit(0, [1], ())
    assert stats["cores"] == len(pars)**4
    print("m =", m, "n =", n, "cores =", stats["cores"],
          "augmented parameter choices =", stats["cores"]*len(targets),
          "cores with zero before w =", stats["zero_without_w"],
          "cores needing w =", stats["need_w"],
          "missing-w histogram among those =", dict(sorted(misses_hist.items())),
          "counterexamples =", stats["counterexamples"],
          "first =", first_bad, flush=True)

for m in (1, 2, 3, 4):
    experiment(m)
```
