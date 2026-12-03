```python
from functools import cache, lru_cache
from math import comb
from fractions import Fraction

@lru_cache(maxsize=32768)
def column(b, h):
    return comb(b + h, h), comb(b + h - 1, h - 1) if h else 0

def transition(a, b, r):
    d, e, f = (a[k] + r - b[k] for k in range(3))
    if min(d, e, f) < 0 or (d | e | f) & 1:
        return 0
    P, U = column(b[0], d // 2)
    Q, V = column(b[1], e // 2)
    R, W = column(b[2], f // 2)
    det = P*(Q*R - V*W) - U*(V*R + Q*W + 2*V*W)
    assert det >= 0
    return det

@cache
def first(p):
    states = []
    for s in range(0, min(8, p + 1) + 1, 2):
        for y in range(p % 2, s + 1, 2):
            a = (p + 1 - s, y, s - y)
            w = transition((1, 0, 0), a, p)
            if w:
                states.append((a, w))
    return states

@cache
def result(p, q):
    n = p + q
    assert n >= 8 and n % 2 == 0
    row = tuple(sum(w * transition(a, (n - 7, y, 8 - y), q)
                    for a, w in first(p)) for y in range(0, 9, 2))
    A, B, C, B1, A1 = row
    assert (B, A) == (B1, A1)
    assert A > 0 and B >= 4*A and C >= 2*B - 2*A
    return A, B, C, B*B - 4*A*(C - 2*A)

def record(p, q):
    return (p, q, (p + q)//2 - 4, *result(p, q))

print("Records are (p,q,i,A,B,C,Delta)")
assert result(4, 4) == (1, 150, 522, 20420)
print("Benchmark:", record(4, 4))

def search():
    closest = {}
    counts = [0, 0]
    for n in range(8, 201, 2):
        for p in range(1, n):
            q = n - p
            A, B, C, D = result(p, q)
            if D < 0:
                return record(p, q)
            parity = p % 2
            counts[parity] += 1
            margin = Fraction(D, B*B)
            if parity not in closest or margin < closest[parity][0]:
                closest[parity] = margin, record(p, q)
    print("Exhaustive through N=200, counts by block parity:", counts)
    for parity, (margin, rec) in sorted(closest.items()):
        print("Smallest Delta/B^2, parity", parity, ":", margin, rec)
    for parity in (0, 1):
        sizes = sorted({2*k + parity for k in (1, 2, 3, 4, 5, 10, 100,
                                               1000, 10**6, 10**12)}
                       | ({1} if parity else set()))
        for p in sizes:
            for q in sizes:
                if p + q >= 8 and result(p, q)[3] < 0:
                    return record(p, q)
    print("No negative Delta on the additional large-block grid.")
    return None

# Test for an all-parameter certificate, not just a finite search.
# Partition each parity class into singletons below 10 and one ray.
# On a ray the binomials are polynomials in the half-block parameter:
# if the intermediate y+z=2k, first-block degree <=3k; the second
# block has p-degree <=4-k and q-degree <=4-k+8. Hence Delta has
# degree <=24 in each ray parameter separately.
def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a, b in zip(v, v[1:])]
    return out

def certificate():
    failures = []
    cells = coeffs = zeros = 0
    minimum_constant = None
    for parity in (0, 1):
        base = 10 + parity
        pieces = [(p, False) for p in range(1 if parity else 2, base, 2)]
        pieces.append((base, True))
        for p, pray in pieces:
            for q, qray in pieces:
                if p + q < 8:
                    continue
                rows = [[result(p + 2*u, q + 2*v)[3]
                         for v in range(25 if qray else 1)]
                        for u in range(25 if pray else 1)]
                newton = []
                while rows:
                    newton.append(differences(rows[0]))
                    rows = [[y-x for x, y in zip(a, b)]
                            for a, b in zip(rows, rows[1:])]
                u, v = 31 if pray else 0, 29 if qray else 0
                extrapolated = sum(c*comb(u, j)*comb(v, k)
                                   for j, row in enumerate(newton)
                                   for k, c in enumerate(row))
                assert extrapolated == result(p + 2*u, q + 2*v)[3]
                flat = [c for row in newton for c in row]
                cells += 1
                coeffs += len(flat)
                zeros += flat.count(0)
                c0 = newton[0][0]
                minimum_constant = c0 if minimum_constant is None else min(minimum_constant, c0)
                if min(flat) < 0:
                    failures.append((p, pray, q, qray, sum(c < 0 for c in flat)))
    print("Newton certificate: cells, coefficients, zeros, minimum constant:",
          cells, coeffs, zeros, minimum_constant)
    print("Cells with negative Newton coefficients (base,ray,base,ray,count):",
          failures)
    if not failures and minimum_constant > 0:
        print("CERTIFIED: Delta > 0 for all admissible ordered pairs in this hypothesis.")

hit = search()
if hit is not None:
    print("COUNTEREXAMPLE:", hit)
else:
    certificate()
```
