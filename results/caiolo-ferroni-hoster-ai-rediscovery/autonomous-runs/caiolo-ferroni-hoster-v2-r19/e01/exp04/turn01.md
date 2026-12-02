```python
from functools import cache
from math import comb
import sympy as sp

n, b, y = sp.symbols("n b y")  # y = b/n^6

@cache
def flags(kind, j, mask):
    """Chains of the specified proper ranks below B_j or C_j."""
    if not mask:
        return 1
    h = mask.bit_length()
    rest = mask ^ (1 << (h - 1))
    boolean = comb(j, h) * flags("B", h, rest)
    if kind == "B":
        return boolean
    return n**h * boolean + comb(j, h - 1) * flags("C", h - 1, rest)

f = [1]
for mask in range(1, 64):
    h = mask.bit_length()
    rest = mask ^ (1 << (h - 1))
    v = (comb(7, h) * n**h * flags("B", h, rest)
         + comb(7, h - 1) * flags("C", h - 1, rest))
    if h == 6:
        # Below rank 6 the proper flats of U_{6,7} are subsets of seven points.
        v += b * (flags("B", 7, rest) - 7 * flags("B", 6, rest))
    f.append(v)

beta = f.copy()
for i in range(6):
    for mask in range(64):
        if mask & (1 << i):
            beta[mask] -= beta[mask ^ (1 << i)]

# Theorem 4.9: omitted ranks form a stable subset of {1,...,5}.
G = [sp.expand(sum(beta[63 ^ m] for m in range(32)
                   if not (m & (m << 1)) and m.bit_count() == k))
     for k in range(4)]
print("Gamma coefficients, constant through cubic:", G)
assert [g.coeff(b) for g in G] == [-1, -114, -720, -272]

def disc(g):
    d, c, B, a = g
    return B**2*c**2 - 4*a*c**3 - 4*B**3*d - 27*a**2*d**2 + 18*a*B*c*d

D = disc([sp.Poly(g, b, n) for g in G])
assert D.degree(b) == 4
dj = [sum(v*n**i for (h, i), v in D.terms() if h == j) for j in range(5)]

# First isolate all quartic roots, not merely roots in the realizable range.
# The signs are those of the consecutive gaps, from left to right.
for N in (2, 3, 10, 100, 1000):
    q = sp.Poly.from_list([dj[j].subs(n, N)*N**(6*j)
                           for j in range(4, -1, -1)], y)
    iso = q.intervals(eps=sp.Rational(1, 1000))
    boxes = [lr for lr, mult in iso]
    samples = ([boxes[0][0]-1]
               + [(r+l)/2 for (_, r), (l, _) in zip(boxes, boxes[1:])]
               + [boxes[-1][1]+1]) if boxes else [0]
    print("n =", N, "root isolators in b/n^6 (with multiplicities):", iso,
          "gap signs:", [sp.sign(q.eval(t)) for t in samples])

# At most n^6 transversals have a prescribed sum: six coordinates force the seventh.
# For 0 <= b < n^6 set b=n^6*u/(1+u). For each power u^k print an
# exact sign certificate for its coefficient as a polynomial in t=n-2.
rows = []
for k in range(5):
    qk = sp.Poly(sum(comb(4-j, k-j)*dj[j]*n**(6*j)
                     for j in range(k+1)), n).shift(2)
    cs = qk.all_coeffs()
    rows.append(min(cs) >= 0 and qk.nth(0) > 0)
    print("u power, t degree, smallest coefficient, constant, #negative:",
          k, qk.degree(), min(cs), qk.nth(0), sum(1 for c in cs if c < 0))
print("Strict positivity on all 0 <= b <= n^6, n >= 2 certified:", all(rows))

def realized(N, s):
    if s < 0:
        return 0
    return sum((-1)**j * comb(7, j) * comb(s-j*N+6, 6)
               for j in range(min(7, s//N)+1))

gn = sp.lambdify((n, b), G, modules="math")
N, s = 2, 3
v = realized(N, s)
g = gn(N, v)
print("Central example (n,s,b,Gamma coefficients,discriminant):",
      (N, s, v, g, disc(g)))

if not all(rows):
    for N in range(2, 251):
        for s in range(-1, 7*(N-1)//2+1):  # other half by symmetry
            v = realized(N, s)
            g = gn(N, v)
            if disc(g) < 0:
                print("REALIZED HIT:", N, s, v, g, disc(g))
                break
        else:
            continue
        break
    else:
        print("No realized hit for any n from 2 through 250.")
```
