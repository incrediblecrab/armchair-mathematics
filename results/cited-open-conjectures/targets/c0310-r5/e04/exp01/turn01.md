```python
from functools import cache
from fractions import Fraction
from itertools import permutations
import sympy as sp

# Verify the proposed signed density's nth moment symbolically for every n.
# H = H_n, Q = H_n^(2); gamma differentiation gives the log moments.
n, H, Q = sp.symbols("n H Q")
h1, q1 = H + 1/(n+1), Q + 1/(n+1)**2
h2, q2 = h1 + 1/(n+2), q1 + 1/(n+2)**2
prod1 = (n+1)*H - n
prod2 = prod1**2 - ((n+1)**2*Q - 2*(n+1)*H + n)
int1 = (n+1)*(h1-1)
int2 = (n+1)*((n+2)*((h2-1)**2-q2) - ((h1-1)**2-q1) + 1)
assert sp.cancel(prod1-int1) == sp.cancel(prod2-int2) == 0
print("Symbolic moment residuals, orders 1 and 2: 0, 0")

# A = H_R-1+sum(y log y), V = Var_y(log y), W = sum(y^2).
# The two Gamma log-moment terms below arise from S^2 and S, divided by R.
R, A, T, V, W, Z = sp.symbols("R A T V W Z")
radial = ((R+1)*((A+1/(R+1))**2 + Z-T-1/(R+1)**2)
          - (A**2 + Z-T) - V - Z*(R+1)*W + 1+Z)
compact = R*(A**2-T) + 2*A + 1-V + (R+1)*Z*(1-W)
assert sp.cancel(radial-compact) == 0
print("Integrated radial kernel / R:", compact)

def product_jet(indices):
    a, b, c = 1, 0, 0
    for m in indices:
        for h in range(1, m+1):
            d = m+1-h
            a, b, c = h*a, h*b+d*a, h*c+d*b
    return a, b, c

mom = [product_jet((m,)) for m in range(64)]

@cache
def minor(J):
    if not J:
        return 1, 0, 0
    i = len(J)-1
    a = b = c = 0
    for j, k in enumerate(J):
        x, y, z = mom[i+k]
        u, v, w = minor(J[:j]+J[j+1:])
        s = (-1)**(i+j)
        a += s*x*u
        b += s*(x*v+y*u)
        c += s*(x*w+y*v+z*u)
    return a, b, c

def columns(r, budget, least=0, pos=0):
    if pos == r:
        yield ()
        return
    for g in range(least, budget//(r-pos)+1):
        for tail in columns(r, budget-g, g, pos+1):
            yield (pos+g,)+tail

def independent(J):
    total = 0
    for p in permutations(J):
        inv = sum(x > y for j, x in enumerate(p) for y in p[j+1:])
        total += (-1)**inv * product_jet(i+k for i, k in enumerate(p))[2]
    return total

total = 0
for r in range(1, 8):
    count = 0
    best = ratio = None
    for J in columns(r, 63-r*r):
        D = r*(r-1)//2 + sum(J)
        if D < 2:
            continue
        a, _, c = minor(J)
        assert a > 0 and D+r < 64
        if c <= 0:
            alt = independent(J)
            assert alt == c
            print("Nonpositive hit: I, J, D, coefficient =", tuple(range(r)), J, D, alt)
            raise SystemExit
        count += 1
        if best is None or c < best[0]:
            best = c, J
        if ratio is None or c*ratio[1] < ratio[0]*a:
            ratio = c, a, J
    total += count
    print("rank", r, "positive", count, "minimum (coefficient,J)", best,
          "minimum normalized", Fraction(ratio[0], ratio[1]), "at", ratio[2])
print("Total positive consecutive-row quadratic coefficients:", total)
```
