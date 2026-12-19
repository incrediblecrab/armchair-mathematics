```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial

pairs = list(combinations(range(4), 2))
splits = [(i, j, *sorted({0, 1, 2, 3} - {i, j}), (-1)**(i+j+1))
          for i, j in pairs]

@cache
def paths(m, h):
    return comb(m+h, m) if min(m, h) >= 0 else 0

def counts(lam, mu):
    s, r = mu
    d = sum(lam) - s - r
    alpha = [v+i for i, v in enumerate(lam)]
    beta = (s, r+1, 3, 3)
    m = [[alpha[i]-beta[j]-i+j for i in range(4)] for j in range(4)]
    P, Q = [0], [0]
    cumulative = [0]*6
    for t in range(1, d+2):
        col = [[paths(m[j][i], t-1+i-j) for i in range(4)] for j in range(4)]
        u, v, w, z = col
        p = q = 0
        for h, (i, j, k, l, sign) in enumerate(splits):
            top = sign*(u[i]*v[j]-u[j]*v[i])
            bottom = w[k]*z[l]-w[l]*z[k]
            # At lower flag k0, the last two columns use t-k0+1 instead of t.
            cumulative[h] += bottom
            p += top*cumulative[h]
            q += top*bottom
        P.append(p)
        Q.append(q)
    return P, Q

def ideal_count(lam, lower):
    # A two-label filling is determined by the row lengths of its label-1 ideal,
    # after adjoining the removed strict diagram.
    ways = {0: 1}
    for lo, hi in reversed(list(zip(lower, lam))):
        ways = {x: sum(v for y, v in ways.items() if y == 0 or y < x)
                for x in range(lo, hi+1)}
    return sum(ways.values())

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def scaled_monomials(C):
    # Newton interpolation, returned in the monomial basis times d!.
    d = len(C)-1
    p, scale = [C[d]], 1
    for j in reversed(range(d)):
        scale *= j+1
        p = ([scale*C[j]-j*p[0]]
             + [p[h-1]-j*p[h] for h in range(1, len(p))]
             + [p[-1]])
    assert scale == factorial(d) and sum(p) == scale
    return p, scale

for n in (16, 24, 32):
    rows = []
    signs = [0, 0, 0]  # negative, zero, positive nonconstant coefficients
    for r in (2, n//3):
        for s in (r+2, n-2):
            corrections = []
            for a, b in product(range(3), repeat=2):
                lam = (n+7, n+4+a, n+1+b, n-2)
                mu = (s, r)
                d = sum(lam)-sum(mu)
                P, Q = counts(lam, mu)
                assert P[1] == Q[1] == 1
                assert P[2] == ideal_count(lam, (s,r,0,0))
                assert Q[2] == ideal_count(lam, (s,r,1,0))
                C, B = differences(P), differences(Q)
                assert C[d+1] == 0 and B[d:] == [0, 0]
                assert min(C[1:d+1]) > 0 and min(B[1:d]) > 0
                p, scale = scaled_monomials(C[:d+1])
                slope = Fraction(p[1], scale)
                base = sum(Fraction((-1)**(j-1)*B[j], j) for j in range(1, d))
                assert base == Fraction(1, 4*comb(n+7, 4))
                correction = slope-base
                corrections.append(str(correction))
                rows.append((slope, correction, lam, mu, d, P[:4], Q[:4]))
                for j, v in enumerate(p[1:], 1):
                    signs[1+(v>0)-(v<0)] += 1
                    if v < 0:
                        print("CANDIDATE", lam, mu, "degree", j,
                              "coefficient", Fraction(v, scale), flush=True)
            print("corrections n,r,s =", (n,r,s), "in lexicographic (a,b) order:",
                  " ".join(corrections))
    print("BATCH", n, "shapes", len(rows), "coefficient signs (-,0,+)", signs,
          "Q slope", base, "correction signs (-,0,+)",
          [sum((c>0)-(c<0) == sign for _,c,*_ in rows) for sign in (-1,0,1)])
    for tag, val in (("min", min(x[0] for x in rows)), ("max", max(x[0] for x in rows))):
        for slope, corr, lam, mu, d, P0, Q0 in rows:
            if slope == val:
                print(tag, "lambda/mu", lam, mu, "d", d, "shifted slope", str(slope),
                      "correction", str(corr), "shifted/Q slope ratio", str(slope/base),
                      "P(0..3)", P0, "Q(0..3)", Q0)
```
