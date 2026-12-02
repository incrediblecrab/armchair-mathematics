```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import sympy as sp

x = sp.symbols("x")
counts, signs, feasibility, factor_patterns = Counter(), Counter(), Counter(), Counter()
examples, survivors = {}, []

def sturm(q, a, b, c):
    # Leading minors of den(q)*(qI+L). The sign variations count roots
    # of det(tI+L) strictly above q, since L is similar to a Jacobi matrix.
    r, s = q.numerator, q.denominator
    old, cur = 1, r + s*a[0]
    minors = [old, cur]
    for j in range(1, 6):
        old, cur = cur, (r+s*a[j])*cur - s*s*b[j-1]*c[j]*old
        minors.append(cur)
    nz = [v > 0 for v in minors if v]
    return sum(i != j for i, j in zip(nz, nz[1:])), cur

def sign(v):
    return int(v > 0) - int(v < 0)

def isolate(a, b, c):
    # The target t is the largest root of det(tI+L).
    lo, hi = Q(0), Q(64)
    while True:
        q = (lo+hi)/2
        above, det = sturm(q, a, b, c)
        if above:
            lo = q
        elif det == 0:
            return (q, q), sign(201-(25*q-324)**2), sign(47289-121*q*q)
        else:
            hi = q
        if hi-lo > Q(1, 256):
            continue
        v, w = 25*lo-324, 25*hi-324
        min_sq = 0 if v <= 0 <= w else min(v*v, w*w)
        # Exact interval bounds for positive multiples of D(9,10), D(9,11).
        p = (201-max(v*v, w*w), 201-min_sq)
        h = (47289-121*hi*hi, 47289-121*lo*lo)
        if sign(p[0]) == sign(p[1]) and sign(h[0]) == sign(h[1]):
            nlo, dlo = sturm(lo, a, b, c)
            if nlo == 1 and dlo != 0:
                return (lo, hi), sign(p[0]), sign(h[0])

def layers(b, c):
    sizes = [1]
    for j in range(1, 6):
        size, rem = divmod(sizes[-1]*b[j-1], c[j])
        if rem:
            return None
        sizes.append(size)
    return sizes

def intersection_failure(L, a, b, c):
    I = sp.eye(6)
    prev, cur = I, L
    for i in range(1, 5):
        prev, cur = cur, ((L-a[i]*I)*cur-b[i-1]*prev)/c[i+1]
        for h in range(6):
            for j in range(6):
                z = cur[h, j]  # p^h_{i+1,j}
                if z.q != 1 or z < 0:
                    return (h, i+1, j, str(z))
    return None

def multiplicity_test(L, n):
    F = sp.Poly(L.charpoly(x).as_expr(), x, domain=sp.QQ)
    H = sp.Poly(L[1:, 1:].charpoly(x).as_expr(), x, domain=sp.QQ)
    factors = F.factor_list()[1]
    assert all(e == 1 for f, e in factors)
    pattern = tuple(sorted(f.degree() for f, e in factors))
    for f, e in factors:
        r, s = (n*H).rem(f), F.diff().rem(f)
        assert not s.is_zero
        m = r.LC()/s.LC()
        if r != s.mul_ground(m):
            return pattern, (str(f.as_expr()), "nonproportional residues")
        if m.q != 1 or m <= 0:
            return pattern, (str(f.as_expr()), "multiplicity "+str(m))
    return pattern, None

for tup in combinations_with_replacement(range(1, 14), 4):
    # Odd girth 11 forces a_0=...=a_4=0 and a_5>0.
    c = (0, 1, *tup)
    b = tuple(33-c[j] for j in range(5)) + (0,)
    a = (0,)*5 + (33-c[5],)
    counts["enumerated"] += 1
    bracket, s10, s11 = isolate(a, b, c)
    signs[s10, s11] += 1
    if (s10, s11) != (1, 1):
        continue
    counts["strictly beats both"] += 1
    above, det = sturm(Q(c[5]), a, b, c)
    if not above and det != 0:  # t<c_5, violates the last-layer Hoffman bound
        continue
    counts["also c5<=t"] += 1
    K = layers(b, c)
    if K is None:
        continue
    counts["also integral layers"] += 1
    L = sp.diag(*a)
    for j in range(5):
        L[j, j+1], L[j+1, j] = b[j], c[j+1]
    bad_p = intersection_failure(L, a, b, c)
    pattern, bad_m = multiplicity_test(L, sum(K))
    factor_patterns[pattern] += 1
    key = (bad_p is None, bad_m is None)
    feasibility[key] += 1
    row = dict(c2_to_c5=tup, t_interval=tuple(map(str, bracket)), layers=K,
               intersection_failure_hij_value=bad_p, multiplicity_failure=bad_m)
    examples.setdefault((key, pattern), row)
    if key == (True, True):
        survivors.append(row)

assert counts["enumerated"] == 1820
print("Counts:", dict(counts))
print("Sign counts (D9,10; D9,11):", sorted(signs.items()))
print("Integral-layer winners: (all intersection numbers pass, all multiplicities pass):",
      sorted(feasibility.items()))
print("Factor degree patterns among integral-layer winners:", sorted(factor_patterns.items()))
for key, row in sorted(examples.items()):
    print("Example", key, row)
print("All realization targets:", survivors)
```
