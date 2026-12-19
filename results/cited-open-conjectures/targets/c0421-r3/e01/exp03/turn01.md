```python
from fractions import Fraction
from typing import NamedTuple

import numpy as np
from sympy import isprime

class Row(NamedTuple):
    p: int
    n: int
    before: int       # deg U just before row n
    endpoint: int     # all nonresidue roots of Q_n
    new: int          # deg gcd(U, Q_n)
    survivors: int
    witness: int
    product: int      # product of the unscaled Q_r(witness), modulo p
    first_3_4: int
    first_2: int

def test(p):
    n = (p - 1) // 2
    nr = np.ones(p, dtype=bool)
    t = np.arange(n + 1, dtype=np.int64)
    nr[t*t % p] = False
    c = np.flatnonzero(nr).astype(np.int64)
    assert len(c) == n

    forced = [pow(3, -1, p), 3*pow(5, -1, p) % p,
              3*pow(4, -1, p) % p, 2]
    ix = np.searchsorted(c, forced)
    assert len(set(forced)) == 4 and np.array_equal(c[ix], forced)

    # B_r = r! Q_r; these factorials are units for r <= n.
    a = np.ones_like(c)
    b = a.copy()
    first = np.full(n, -1, dtype=np.int32)
    for r in range(1, n):
        lead = (2*r + 1)*b
        if r & 1:
            lead *= c
        a, b = b, (lead - (r*r % p)*a) % p
        hit = b == 0
        first[hit & (first == -1)] = r + 1

    assert tuple(first[ix[:2]]) == (2, 3) and np.all(hit[ix[2:]])
    end_new = c[first == n]
    live = c[first == -1]
    before = len(live) + len(end_new)
    if p == 29:
        print("p=29 first hit by nonresidue (-1 means survives):",
              dict(zip(c.tolist(), first.tolist())))
        print("p=29 endpoint gcd roots:", end_new.tolist())
    if not len(live):
        print("COUNTEREXAMPLE p =", p, "certificate (c, vanishing r):",
              list(zip(c.tolist(), first.tolist())), flush=True)
        return None

    # Check one survivor using the ordinary, unscaled Legendre recurrence.
    w = int(live[0])
    x = y = product = 1
    for r in range(1, n):
        q = ((2*r + 1)*(w if r & 1 else 1)*y - r*x)*pow(r+1, -1, p) % p
        product = product*q % p
        x, y = y, q
    assert pow(w, n, p) == p-1 and product != 0
    return Row(p, n, before, int(hit.sum()), len(end_new), len(live),
               w, product, int(first[ix[2]]), int(first[ix[3]]))

rows = []
for p in range(29, 20001, 120):
    if isprime(p):
        row = test(p)
        if row is None:
            break
        rows.append(row)
else:
    print("All primes p = 29 mod 120 through 20000:", len(rows))
    print("Columns:", Row._fields)
    for s in rows[:5]:
        print(tuple(s))
    print("Smallest final survivor fraction:",
          tuple(min(rows, key=lambda s: Fraction(s.survivors, s.n))))
    print("Largest fraction of remaining nonresidues hit at endpoint:",
          tuple(max(rows, key=lambda s: Fraction(s.new, s.before))))
    print("Largest absolute new endpoint count:", tuple(max(rows, key=lambda s: s.new)))
    print("Largest prime:", tuple(rows[-1]))
    print("Primes where 3/4, 2, both, respectively, were first hit at n:",
          sum(s.first_3_4 == s.n for s in rows),
          sum(s.first_2 == s.n for s in rows),
          sum(s.first_3_4 == s.first_2 == s.n for s in rows))
    print("By (lo, hi]: lo hi primes total_n before endpoint new survivors")
    for lo, hi in [(0, 1000), (1000, 5000), (5000, 10000), (10000, 20000)]:
        group = [s for s in rows if lo < s.p <= hi]
        print(lo, hi, len(group), *(sum(getattr(s, k) for s in group)
              for k in ("n", "before", "endpoint", "new", "survivors")))
```
