```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb
from fractions import Fraction
from sympy import Poly, symbols

t, h = symbols("t h")

@cache
def block(a, b, c, r):
    """[u^r] A^a B^b C^c, keyed by the exponents of x,y,z."""
    if r == 0:
        return {(a, b, c): 1}
    if a:
        base = block(a-1, b, c, r)
        extra = block(a-1, b+1, c+1, r-1)
        out = {(i+1, j, k): v for (i, j, k), v in base.items()}
    elif b:
        base = block(a, b-1, c, r)
        extra = block(a+1, b-1, c+1, r-1)
        out = {(i, j+1, k): v for (i, j, k), v in base.items()}
    elif c:
        base = block(a, b, c-1, r)
        extra = block(a+1, b+1, c-1, r-1)
        out = {(i, j, k+1): v for (i, j, k), v in base.items()}
    else:
        return {}
    for key, v in extra.items():
        out[key] = out.get(key, 0) + v
    return out

@cache
def F(parts):
    if not parts:
        return {(1, 0, 0): 1}
    old, r = F(parts[:-1]), parts[-1]
    out = defaultdict(int)
    for (a, b, c), v in old.items():
        for key, w in block(a, b, c, r).items():
            out[key] += v*w
    n = sum(parts)
    v = n-r+1
    assert sum(out.values())*(v+2*r) == sum(old.values())*v*comb(v+2*r, r)
    assert all(a+b+c == n+1 and a%2 != n%2 and b%2 == c%2 == n%2
               for a, b, c in out)
    return dict(out)

def sign(x):
    return 1 if x > 0 else -1 if x < 0 else 0

def variations(signs):
    s = [x for x in signs if x]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(p):
    g = p.sqf_part().to_field()
    seq = [g]
    if g.degree() > 0:
        seq.append(g.diff())
        while seq[-1].degree() > 0:
            rem = -seq[-2].rem(seq[-1])
            assert not rem.is_zero
            seq.append(rem.quo_ground(abs(rem.LC())))
    return (g.degree(),
            variations(sign(q.LC())*(-1)**q.degree() for q in seq),
            variations(sign(q.TC()) for q in seq),
            variations(sign(q.LC()) for q in seq))

def gamma_coeffs(row):
    d = len(row)-1
    residual = row.copy()
    gamma = []
    for j in range(d//2+1):
        g = residual[j]
        gamma.append(g)
        for l in range(d-2*j+1):
            residual[j+l] -= g*comb(d-2*j, l)
    assert not any(residual)
    return gamma  # descending coefficients of H

counts = Counter()
groups = defaultdict(list)
bad = []
zero = 0
for last in (7, 8):
    for parts in permutations((2, 3, 4, 6, last)):
        n = sum(parts)
        f = F(parts)
        for i in (2, 3, 4, 5):
            d = n//2-i
            row = [0]*(d+1)
            for (a, b, c), v in f.items():
                if a//2 == i:
                    row[b//2] += v
            if not any(row):
                zero += 1
                continue
            assert row == row[::-1]
            gamma = gamma_coeffs(row)
            P = Poly.from_list(row[::-1], t, domain="ZZ")
            H = Poly.from_list(gamma, h, domain="ZZ")
            hs, ps = sturm(H), sturm(P)
            counts[n, i, H.degree(), hs, P.degree(), ps] += 1
            groups[n, i].append(gamma)
            if ps[1]-ps[3] < ps[0]:
                bad.append((parts, i, row, gamma, hs, ps))
            if parts == (2, 3, 4, 6, 7) and i == 2:
                print("Example: ordering, i, P ascending, H descending, H/P Sturm:",
                      parts, i, row, gamma, hs, ps)

print("Sturm tuples are (square-free degree, V(-inf), V(0), V(+inf)).")
for key, count in sorted(counts.items()):
    print("(N, i, deg H, H Sturm, deg P, P Sturm):", key, "rows:", count)
print("zero rows:", zero, "nonreal rows:", len(bad))
for case in bad[:3]:
    print("Counterexample (ordering, i, P ascending, H descending, H/P Sturm):", case)
assert sum(counts.values()) + zero == 960

# Seek common rational separators to certify the absence of a pair collision
# across a whole group of orderings with just one alternating sign pattern.
grid = sorted({-Fraction(m, 4)*Fraction(2)**e
               for e in range(-20, 25) for m in (4, 5, 6, 7)})
for key, polys in sorted(groups.items()):
    k = len(polys[0])-1
    if not all(g[0] > 0 and g[-1] > 0 for g in polys):
        continue
    s, separators = (-1)**k, []
    for x in grid:
        a, b = x.numerator, x.denominator
        weights = [a**(k-j)*b**j for j in range(k+1)]
        if all(s*sum(c*w for c, w in zip(g, weights)) < 0 for g in polys):
            separators.append(str(x))
            s = -s
            if len(separators) == k-1:
                break
    if len(separators) == k-1 and s == -1:
        print("Common H sign alternation at (-inf, separators, 0):", key, separators)
```
