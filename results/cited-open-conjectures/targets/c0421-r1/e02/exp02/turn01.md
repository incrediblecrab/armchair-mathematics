```python
from fractions import Fraction
from itertools import count, islice
import numpy as np
from sympy import isprime

primes = list(islice((15*k-1 for k in count(667) if isprime(15*k-1)), 32))

def witness_product(p, c):
    # L_n = n! Q_n(c); restore the paper's normalization in the product.
    m = (p-1)//2
    a = b = fact = numerator = denominator = 1
    for n in range(2, m+1):
        a, b = b, ((2*n-1)*(c if n % 2 == 0 else 1)*b - (n-1)**2*a) % p
        fact = fact*n % p
        numerator = numerator*b % p
        denominator = denominator*fact % p
    return numerator * pow(denominator, -1, p) % p

results = []
print("p m h control full_survivors least_survivor B", flush=True)
for p in primes:
    m, k = (p-1)//2, (p+1)//15
    is_nr = np.ones(p, dtype=bool)
    is_nr[0] = False
    t = np.arange(1, m+1, dtype=np.int64)
    is_nr[t*t % p] = False
    c = np.flatnonzero(is_nr).astype(np.int64)
    assert len(c) == m and p**3+p**2 < 2**63

    curve = [i*k-1 for i in range(1, 8)]
    control = [i*k+1 for i in range(1, 8)]
    selected = set(curve + control)
    roots = {}
    first_hit = np.full(m, -1, dtype=np.int32)
    a = np.ones_like(c)
    b = a.copy()
    for n in range(2, m+1):
        inv = pow(n, -1, p)
        q = (((2*n-1)*inv) % p)*b
        if n % 2 == 0:
            q *= c
        q += (((1-n)*inv) % p)*a
        q %= p
        zero = q == 0
        first_hit[zero & (first_hit == -1)] = n
        if n in selected:
            roots[n] = set(map(int, c[zero]))
        a, b = b, q

    assert all(roots[r].isdisjoint(roots[s]) for r, s in zip(curve, control))
    groups = [set().union(*(roots[i*k-1] for i in indices))
              for indices in [(5,), (3, 6), (1, 2, 4, 7)]]
    hits = set.union(*groups)
    ctrl = set().union(*(roots[n] for n in control))
    live = c[first_hit == -1]
    if len(live):
        w = int(live[0])
        B = witness_product(p, w)
        assert pow(w, m, p) == p-1 and B != 0
    else:
        w = B = None
        print("COFACTOR 1; (nonresidue, vanishing row):",
              list(zip(c.tolist(), first_hit.tolist())))
    h, hc = len(hits), len(ctrl)
    sizes = [len(g) for g in groups]
    only = [len(g - set().union(*(groups[:j] + groups[j+1:])))
            for j, g in enumerate(groups)]
    results.append((p, m, h, hc, len(live), w, B, sizes, only,
                    [len(roots[n]) for n in curve], [len(roots[n]) for n in control]))
    print(p, m, h, hc, len(live), w, B, flush=True)

best = max(Fraction(r[2], r[1]) for r in results)
print("max h/m:", best)
for p, m, h, hc, s, w, B, sizes, only, degrees, controls in results:
    if Fraction(h, m) == best:
        print("winner:", p, "seven-row uncovered:", m-h,
              "hit by remaining rows among uncovered:", m-h-s,
              "final cofactor degree:", s)
        print("row counts (curve; control):", degrees, controls)
        print("group unions (d=3, d=5, primitive); exclusive counts:", sizes, only)
print("sum m,h,control,full_survivors:", [sum(r[j] for r in results) for j in (1, 2, 3, 4)])
print("curve >, =, < control:", [sum(np.sign(r[2]-r[3]) == d for r in results)
                                  for d in (1, 0, -1)])
print("total group unions; exclusive counts:",
      [[sum(r[col][j] for r in results) for j in range(3)] for col in (7, 8)])
```
