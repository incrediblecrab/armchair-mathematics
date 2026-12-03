```python
from collections import Counter
from fractions import Fraction
from math import isqrt
import numpy as np
from sympy import primerange

def class_number(p):
    # Reduced positive definite forms (a,b,d) of fundamental discriminant -p.
    h = 0
    for a in range(1, isqrt(p // 3) + 1):
        for b in range(-a, a + 1):
            d, rem = divmod(b*b + p, 4*a)
            if rem == 0 and a <= d and not (b < 0 and (abs(b) == a or a == d)):
                h += 1
    return h

def experiment(p):
    n, cls = (p - 1) // 2, p % 8
    inv = [0] + [pow(k, -1, p) for k in range(1, n + 1)]
    squares = {k*k % p for k in range(1, n + 1)}
    C = np.array([c for c in range(1, p) if c not in squares], dtype=np.int64)
    assert len(C) == n

    # Evaluate the paper's Q_r on every nonresidue via the Legendre recurrence.
    prev = np.ones_like(C)
    cur = np.ones_like(C)
    first = np.zeros_like(C)  # Q_0 = Q_1 = 1, so 0 can denote "no hit".
    for r in range(1, n):
        A, B = (2*r + 1)*inv[r+1] % p, -r*inv[r+1] % p
        prev, cur = cur, (A*(C if r % 2 else 1)*cur + B*prev) % p
        first[(first == 0) & (cur == 0)] = r + 1
    top = set(map(int, C[cur == 0]))
    survivors = int(np.count_nonzero(first == 0))
    new = int(np.count_nonzero(first == n))
    if survivors == 0:
        print("CONJECTURE COUNTEREXAMPLE p, (nonresidue, vanishing row):",
              p, list(zip(C.tolist(), first.tolist())), flush=True)

    # Independently evaluate H_n(lambda) = sum binom(n,k)^2 lambda^k.
    L = np.arange(2, p, dtype=np.int64)
    coeff, t = [1], 1
    for k in range(1, n+1):
        t = t*(n-k+1)*inv[k] % p
        coeff.append(t*t % p)
    H = np.full_like(L, coeff[-1])
    for a in reversed(coeff[:-1]):
        H = (H*L + a) % p
    roots = set(map(int, L[H == 0]))
    h = class_number(p)
    errors = []
    if len(roots) != 3*h:
        errors.append(("Deuring root count", len(roots), 3*h))

    todo, mapped, orbit_counts, details = roots.copy(), set(), Counter(), []
    exceptional = {p-1, 2, inv[2]}
    while todo:
        x = min(todo)
        y = 1-x
        orbit = {x, y % p, pow(x,-1,p), pow(y,-1,p),
                 x*pow(x-1,-1,p) % p, (x-1)*pow(x,-1,p) % p}
        todo -= orbit
        images = {(1+l)**2 * pow(4*l,-1,p) % p for l in orbit}
        hits = images - squares - {0}
        exc = orbit == exceptional
        expected = (1 if cls == 3 else 0) if exc else (3 if cls == 3 else 1)
        if (not orbit <= roots or len(orbit) != (3 if exc else 6)
                or len(hits) != expected or mapped & hits):
            errors.append(("orbit", sorted(orbit), sorted(hits), expected))
        if exc and images != {0, 9*pow(8,-1,p) % p}:
            errors.append(("exceptional images", sorted(images)))
        mapped |= hits
        orbit_counts[(len(orbit), len(hits))] += 1
        if p in (23, 59):
            details.append((sorted(orbit), sorted(hits)))

    pred = ((3 if cls == 3 else 1)*h - 1) // 2
    if len(top) != pred or mapped != top or orbit_counts[(3, int(cls == 3))] != 1:
        errors.append(("top comparison", pred, sorted(top), sorted(mapped)))
    if errors:
        print("HYPOTHESIS MISMATCH", p, errors, flush=True)

    witness = None
    if survivors:
        c = int(C[first == 0][0])
        u = v = product = 1
        for r in range(1, n):
            u, v = v, ((2*r+1)*(c if r % 2 else 1)*v-r*u)*inv[r+1] % p
            product = product*v % p
        assert pow(c,n,p) == p-1 and product != 0
        witness = (c, product)
    if details:
        print("matched-h example: p,h, (orbit, nonsquare c images), "
              "pre/post survivors, (witness, product Q_0..Q_n)",
              p, h, details, (survivors+new, survivors), witness)
    return (p, n, h, len(top), new, survivors, witness, bool(errors)), orbit_counts

rows = {3: [], 7: []}
orbits = {3: Counter(), 7: Counter()}
for p in primerange(5, 4001):
    p = int(p)
    if p % 4 == 3:
        row, counts = experiment(p)
        rows[p % 8].append(row)
        orbits[p % 8].update(counts)

for cls, group in rows.items():
    print("class, primes, largest p, hypothesis mismatches, conjecture failures:",
          cls, len(group), group[-1][0], sum(r[7] for r in group),
          sum(r[5] == 0 for r in group))
    print("(orbit size, nonsquare hits): number of orbits", sorted(orbits[cls].items()))
    print("totals: nonresidues, top hits, first hit at top, final survivors:",
          tuple(sum(r[i] for r in group) for i in (1, 3, 4, 5)))
    large = [r for r in group if r[0] >= 100]
    print("columns: p,n,h,top hits,first hit at top,survivors,(c,product),mismatch")
    print("largest top-hit fraction for p>=100:", max(large, key=lambda r: Fraction(r[3], r[1])))
    print("smallest survivor fraction for p>=100:", min(large, key=lambda r: Fraction(r[5], r[1])))
```
