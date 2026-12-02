```python
from itertools import permutations
from math import floor
import sympy as sp

D = 14
pairs = [(d, p) for d in range(8, D + 1) for p in range(4, d // 2 + 1)]
perms = [(s, (-1)**sum(s[i] > s[j] for i in range(4) for j in range(i+1, 4)))
         for s in permutations(range(4))]

def direct(g):
    I, J = (0, 1, g, g+1), (0, 2, g+1, g+4)
    F = dict.fromkeys(pairs, 0)
    for s, sign in perms:
        # A[d][p] is the coefficient of a^p b^(d-p) in this Leibniz term.
        A = [[0] * (min(d, 7) + 1) for d in range(D+1)]
        A[0][0] = 1
        used = 0
        for i, j in enumerate(s):
            n = I[i] + J[j]
            for h in range(1, n):
                used += 1
                for d in range(min(used, D), 0, -1):
                    row, prev = A[d], A[d-1]
                    for p, c in enumerate(prev):
                        row[p] += (n-h)*c
                        if p+1 < len(row):
                            row[p+1] += h*c
        for d, p in pairs:
            F[d, p] += sign*A[d][p]
    return F

def V(g):
    return 6*g**2*(g-1)**2*(g+1)**2*(g+2)*(g+4)

samples = {g: direct(g) for g in range(3, 33)}
t = sp.symbols("t")  # g = 3 + t
def poly(e):
    return sp.Poly(e, t, domain=sp.QQ)

for d, p in pairs:
    bound = 2*d - 12
    diffs = [sp.Rational(samples[g][d, p], V(g)) for g in range(3, 4+bound)]
    Q, basis = poly(0), poly(1)
    for k in range(bound+1):
        Q += basis.mul_ground(diffs[0])
        diffs = [y-x for x, y in zip(diffs, diffs[1:])]
        basis = (basis * poly(t-k)).mul_ground(sp.Rational(1, k+1))
    assert all(Q.eval(g-3)*V(g) == vals[d, p] for g, vals in samples.items())
    if Q.is_zero:
        print((d, p), "identically zero")
        continue
    roots = Q.intervals(inf=0, eps=sp.Rational(1, 4))
    # These probes cover every root-containing interval and sample every
    # complementary interval that contains a nonnegative integer.
    probes = {0}
    for (lo, hi), mult in roots:
        probes.update(range(max(0, floor(lo)-1), floor(hi)+3))
    neg = sorted(k+3 for k in probes if Q.eval(k) < 0)
    print((d, p), "degree", Q.degree(), "F(3)", samples[3][d, p],
          "min shifted quotient coefficient", min(Q.all_coeffs()),
          "nonnegative root intervals", roots, "negative witness gaps", neg)
    if (d, p) == (8, 4):
        print("F_(8,4)(3+t)/V(3+t) =", Q.as_expr())
    if neg:
        g = neg[0]
        c = direct(g)[d, p]
        assert c == V(g)*Q.eval(g-3) < 0
        print("CERTIFICATE:", "I", (0,1,g,g+1), "J", (0,2,g+1,g+4),
              "(x,a,b) exponents", (4*g+9-d,p,d-p), "coefficient", c)
```
