```python
from math import comb, prod
from fractions import Fraction
from hashlib import sha256
from sympy import Matrix

def grid(r, p, q, t):
    N = p*(r-1) + q*r
    c = [prod(h + (n+1-h)*t for h in range(1, n+1)) for n in range(N+1)]
    return [[c[p*i + q*j] for j in range(r+1)] for i in range(r)]

def exact_div(x, y):
    quotient, remainder = divmod(x, y)
    assert remainder == 0
    return quotient

def pencil_coefficients(H):
    # Triangularize once; normalize the right null vector by the last minor.
    A = [row[:] for row in H]
    r = len(A)
    prev, sign = 1, 1
    for i in range(r-1):
        if not A[i][i]:
            s = next(s for s in range(i+1, r) if A[s][i])
            A[i], A[s] = A[s], A[i]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1, r):
            v = A[j][i]
            for k in range(i+1, r+1):
                A[j][k] = exact_div(pivot*A[j][k] - v*A[i][k], prev)
            A[j][i] = 0
        prev = pivot
    w = [0]*r + [sign*A[-1][r-1]]
    assert w[-1] != 0
    for i in reversed(range(r)):
        w[i] = exact_div(-sum(A[i][k]*w[k] for k in range(i+1, r+1)), A[i][i])
    return [(-1)**ell * w[r-ell] for ell in range(r+1)]

def interpolate(values, d):
    # Delta^m f(0)/m! multiplies the monic falling factorial (t)_m.
    delta = list(values)
    newton, fact = [], 1
    for m in range(len(values)):
        if m:
            fact *= m
        if m <= d:
            newton.append(exact_div(delta[0], fact))
        else:
            assert delta[0] == 0
        delta = [y-x for x, y in zip(delta, delta[1:])]
    a = [newton[d]]
    for m in reversed(range(d)):
        a = ([newton[m] - m*a[0]]
             + [x-m*y for x, y in zip(a, a[1:])]
             + [a[-1]])
    return a

totals = [0, 0, 0]
for r in (9, 12):
    for p, q in ((2, 5), (3, 4)):
        base = (p+q)*comb(r, 2)
        D = base + q*r
        samples = [pencil_coefficients(grid(r, p, q, t)) for t in range(D+1)]
        holdout = grid(r, p, q, -97)
        counts = [0, 0, 0]  # negative, zero, positive
        increasing = 0
        digest = sha256()
        for ell, values in enumerate(zip(*samples)):
            d, gap = base + q*ell, r-ell
            a = interpolate(values, d)
            assert a == a[::-1] and a[0] != 0
            value = 0
            for x in reversed(a):
                value = -97*value + x
            direct = Matrix([row[:gap] + row[gap+1:] for row in holdout])
            assert value == direct.det(method="domain-ge")
            increasing += all(a[k-1] < a[k] for k in range(1, d//2+1))
            for k, x in enumerate(a):
                counts[1 + (x > 0) - (x < 0)] += 1
                if x < 0 and counts[0] == 1:
                    print("COUNTEREXAMPLE", "I", tuple(p*i for i in range(r)),
                          "J", tuple(q*j for j in range(r+1) if j != gap),
                          "a_exponent", d-k, "b_exponent", k, "coefficient", x, flush=True)
            digest.update((",".join(map(str, a)) + "\n").encode("ascii"))
            if ell == r//2:
                ratio = Fraction(a[1], a[0])
        print("r,p,q", (r,p,q), "degrees", (base,D), "minors", r+1,
              "negative,zero,positive", counts, "strict_rise_to_midpoint", increasing,
              "holdouts_passed", r+1, "d1/d0_at_ell_floor(r/2)", ratio,
              "sha256", digest.hexdigest(), flush=True)
        totals = [x+y for x, y in zip(totals, counts)]
print("TOTAL negative,zero,positive:", totals)
```
