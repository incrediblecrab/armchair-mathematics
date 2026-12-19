```python
from fractions import Fraction
from math import isqrt
import numpy as np
from sympy import primerange

B = 10000
primes = list(primerange(3, B + 1))

def test(p):
    n = (p - 1) // 2
    ell = next(q for q in primes if (p + 1) % q)
    t = min(n, (ell - 1) // 2)
    R = min(n, 1 + isqrt(4*n - 1))

    square = np.zeros(p, dtype=bool)
    square[0] = True
    square[np.arange(1, n + 1, dtype=np.int64)**2 % p] = True
    c = np.flatnonzero(~square)
    assert len(c) == n
    first = np.zeros(n, dtype=np.int64)
    prev = np.ones(n, dtype=np.int64)
    cur = prev.copy()
    M = hits = 0
    snapshots = {}
    prefix_roots = []
    for r in range(2, n + 1):
        inv = pow(r, -1, p)
        a, b = (2*r - 1)*inv % p, (1-r)*inv % p
        factor = c if r % 2 == 0 else 1
        prev, cur = cur, (a*factor*cur + b*prev) % p
        zero = cur == 0
        z = int(np.count_nonzero(zero))
        first[zero & (first == 0)] = r
        hits += z
        M += int(bool(square[2*r - 1]) != (r % 2 == 1))
        if r <= t:
            prefix_roots.append(z)
            if r in (2, 3):
                root = (pow(3, -1, p) if r == 2 else 3*pow(5, -1, p)) % p
                assert c[zero].tolist() == [root]
        if r in (t, R, n):
            S = int(np.count_nonzero(first == 0))
            L = r*r//4 - hits
            E = hits - (n-S)
            assert L >= (M+1)//2 and E >= 0
            snapshots[r] = (M, L, E, S)

    assert snapshots[t][0] == 0
    survivors = c[first == 0]
    if not len(survivors):
        print("COUNTEREXAMPLE p =", p, "certificate (nonresidue, first zero row) =",
              list(zip(c.tolist(), first.tolist())), flush=True)
        raise SystemExit

    # Independent scalar check: W_r = r! Q_r(w), then undo the factorials.
    w = int(survivors[0])
    u = v = fact = numerator = denominator = 1
    for j in range(1, n):
        u, v = v, ((2*j+1)*(w if j % 2 else 1)*v - j*j*u) % p
        fact = fact*(j+1) % p
        numerator = numerator*v % p
        denominator = denominator*fact % p
    product = numerator*pow(denominator, -1, p) % p
    assert pow(w, n, p) == p-1 and product != 0
    return (p, t, n, R, snapshots, prefix_roots, w, product)

records = [test(p) for p in primes if p % 24 == 5]
print("All primes <= 10000 in the t>=2 family:", len(records))
print("Snapshot entries are (mismatches, degree loss, repeated hits, survivors).")
def fraction(x):
    return Fraction(x[4][x[2]][3], x[2])

for t in sorted({x[1] for x in records}):
    group = [x for x in records if x[1] == t]
    lo, hi = min(group, key=fraction), max(group, key=fraction)
    print("t =", t, "prime count =", len(group),
          "sum S_n / sum n =", (sum(x[4][x[2]][3] for x in group), sum(x[2] for x in group)),
          "min and max S_n/n (p, fraction) =", (lo[0], str(fraction(lo))), (hi[0], str(fraction(hi))))
    for x in dict.fromkeys([group[0][0], lo[0], group[-1][0]]):
        p, _, n, R, snap, z, w, product = next(y for y in group if y[0] == x)
        print(" p =", p, "prefix row root counts =", z, "at t =", snap[t],
              "at R =", (R, snap[R]), "at n =", (n, snap[n]),
              "(least survivor, product Q_0..Q_n) =", (w, product))
```
