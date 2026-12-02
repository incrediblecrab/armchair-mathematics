```python
from fractions import Fraction
from math import comb, factorial, prod

ends = ((), (3,), (2, 1), (3, 1))

def chain_counts(lam):
    a, n = len(lam), sum(lam)

    def partitions(prefix=()):
        r = len(prefix)
        if r == a:
            yield prefix
            return
        cap = min(lam[r], max(0, prefix[-1] - 1)) if r else lam[0]
        for x in range(cap, -1, -1):
            yield from partitions(prefix + (x,))

    states = list(partitions())  # descending lexicographic order
    idx = {p: i for i, p in enumerate(states)}
    sweeps = []
    for r in reversed(range(a)):
        edges = []
        for i, p in enumerate(states):
            if p[r]:
                q = p[:r] + (p[r] - 1,) + p[r+1:]
                if q in idx:
                    edges.append((i, idx[q]))
        sweeps.append(edges)
    at = {mu: idx[mu + (0,) * (a - len(mu))] for mu in ends}
    f = [0] * len(states)
    f[idx[lam]] = 1
    c = {mu: [f[i]] for mu, i in at.items()}
    for k in range(1, n + 1):
        g = f.copy()
        # Shrinking rows bottom first gives one route for each containment.
        for edges in sweeps:
            for upper, lower in edges:
                g[lower] += g[upper]
        f = [x - y for x, y in zip(g, f)]  # remove equality: (Z-I)f
        for mu, i in at.items():
            c[mu].append(f[i])
    return c

def scaled_coefficients(c, d):
    # Return d! times the ordinary coefficients of sum_k c[k] binom(t,k).
    assert c[d] > 0 and not any(c[d+1:])
    scale = factorial(d)
    out = [0] * (d + 1)
    fall = [1]
    for k in range(d + 1):
        w = c[k] * (scale // factorial(k))
        for j, v in enumerate(fall):
            out[j] += w * v
        fall = [x - k*y for x, y in zip([0] + fall, fall + [0])]
    return out

rows = []
positive = zero = negative = 0
for a in range(4, 7):
    for b in range(max(a, 11-a), 18-a):
        lam = tuple(a + b - 1 - 2*r for r in range(a))
        n = a*b
        c = chain_counts(lam)
        L = {mu: sum((Fraction(v if k % 2 else -v, k)
                      for k, v in enumerate(cs) if k), Fraction())
             for mu, cs in c.items()}
        base = Fraction(factorial(a-1)*factorial(b-1), factorial(a+b-1))
        assert L[()] == base
        ratio = (L[(3,)] + L[(2, 1)]) / base
        assert L[(3, 1)] == (ratio-1)*base

        den = prod(i+j-1 for i in range(1, a+1) for j in range(1, b+1))
        vals = [prod(t+i+j-2 for i in range(1, a+1) for j in range(1, b+1)) // den
                for t in range(n+1)]
        for expected in c[()]:
            assert vals[0] == expected
            vals = [y-x for x, y in zip(vals, vals[1:])]

        for mu in ends[1:]:
            d = n - sum(mu)
            p = scaled_coefficients(c[mu], d)
            assert p[0] == 0 and Fraction(p[1], factorial(d)) == L[mu]
            assert sum(p) == factorial(d)  # Omega(1)=1
            positive += sum(v > 0 for v in p[1:])
            zero += sum(v == 0 for v in p[1:])
            negative += sum(v < 0 for v in p[1:])
            for j, v in enumerate(p):
                if v < 0:
                    print("NEGATIVE", lam, mu, "degree", j,
                          "coefficient", Fraction(v, factorial(d)),
                          "chains c_0..c_d", c[mu][:d+1], flush=True)

        cs = c[(3, 1)]
        rows.append((ratio, a, b, lam, L, 2*cs[1]+cs[2],
                     3*cs[1]+3*cs[2]+cs[3]))
        print("a,b", a, b, "ratio", ratio, "L_(3,1)", L[(3, 1)], flush=True)

m = min(r[0] for r in rows)
print("minimum ratio", m)
for ratio, a, b, lam, L, omega2, omega3 in rows:
    if ratio == m:
        print("minimizer", (a,b), lam, "L by endpoint",
              {mu: str(v) for mu,v in L.items()}, "target Omega(2),Omega(3)", omega2, omega3)
print("outer shapes", len(rows), "positive-degree coefficients across target and controls:",
      positive, "positive,", zero, "zero,", negative, "negative")
```
