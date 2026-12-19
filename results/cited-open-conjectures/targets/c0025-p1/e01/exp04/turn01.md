```python
from fractions import Fraction as F
from math import gcd, prod

BOUND = F(89, 325)

def grassmannians(q, limit):
    m = q - 1
    irreducibles, weights = {}, {}
    unit = [F(1)] + [F(0)] * (m - 1)

    for d in range(1, limit + 1):
        Q = q**d
        roots = [(Q - 1) // m] * m
        for b in range(1, d):
            if d % b == 0:
                for a, count in enumerate(irreducibles[b]):
                    roots[(d // b * a) % m] -= b * count
        assert all(r >= 0 and r % d == 0 for r in roots)
        N = irreducibles[d] = [r // d for r in roots]

        # W[e] is the GL class mass for e degree-d factors, by determinant.
        # Logarithmic differentiation of prod_a A_d(z*y^a)^N[a]
        # gives e*W[e] = sum_t sum_a N[a]*y^(a*t)*W[e-t]/(Q^t-1).
        W = [unit]
        for e in range(1, limit // d + 1):
            row = [F(0)] * m
            for t in range(1, e + 1):
                for a, count in enumerate(N):
                    if count:
                        c = F(count, e * (Q**t - 1))
                        for h, v in enumerate(W[e-t]):
                            row[(h + a*t) % m] += c*v
            W.append(row)
        weights[d] = W

    delta = {}
    totals = [[F(0)] * m for _ in range(limit + 1)]
    priority_types = []

    def visit(n, first, det, reachable, profile):
        if n:
            for a, v in enumerate(det):
                totals[n][a] += v
            if (n, q) != (6, 4):
                sl_mass = m * det[0]
                for k in range(2, n // 2 + 1):
                    key = (n, k)
                    delta.setdefault(key, F(0))
                    if not reachable & (1 << k):
                        delta[key] += sl_mass
                        if (n, q, k) == (9, 4, 2):
                            priority_types.append((profile, sl_mass))
        for d in range(first, limit - n + 1):
            mask = reachable
            for e in range(1, (limit - n) // d + 1):
                mask |= reachable << (d * e)
                out = [F(0)] * m
                for a, u in enumerate(det):
                    if u:
                        for b, v in enumerate(weights[d][e]):
                            if v:
                                out[(a + b) % m] += u*v
                visit(n + d*e, d + 1, out, mask, profile + (d,)*e)

    visit(0, 1, unit, 1, ())
    assert all(row == [F(1, m)] * m for row in totals[1:])

    if q == 4:
        x = delta[9, 2]
        order = prod(q**9 - q**i for i in range(9)) // (m * gcd(9, m))
        degree = (q**9 - 1)*(q**8 - 1) // ((q**2 - 1)*(q - 1))
        assert (order*x).denominator == 1
        assert sum(v for _, v in priority_types) == x
        print("PSL_9(4) on 2-planes: degree, order, derangements, delta, gap")
        print(degree, order, order*x, x, x-BOUND)
        for profile, mass in sorted(priority_types):
            print("  factor degrees", profile, "SL mass", mass)
        print("PSL_9(4) other k:", [(k, str(delta[9,k])) for k in (3,4)])

    key = min(delta, key=delta.get)
    hits = [(n, k, str(x)) for (n, k), x in delta.items() if x < BOUND]
    print("q, cases, minimizing (n,k), exact minimum, decimal, counterexamples:",
          q, len(delta), key, delta[key], round(float(delta[key]), 8), hits,
          flush=True)

for q in (4, 2, 3, 5, 7, 8, 9, 11, 13):
    grassmannians(q, 16)
```
