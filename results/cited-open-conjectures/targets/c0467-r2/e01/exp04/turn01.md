```python
from itertools import product
from functools import cache
from math import prod
import sympy as sp

t = sp.symbols("t")
x = sp.Poly(t, t, domain=sp.ZZ)
one = x**0

# Columns are the homogeneous vertices of T. The 30 points (0,j),
# 0 <= j < 30, have ray coordinates all equal to j/30.
H = sp.eye(29).row_join(-sp.ones(29, 1)).col_join(sp.ones(1, 30))
index = abs(H.det())
assert H * sp.ones(30, 1) == 30 * sp.eye(30)[:, -1]
assert index == 30
U = sum((x**j for j in range(index)), 0*x)

G = list(product(range(5), range(2), range(3)))  # (r^a s^b, z^c)
A = ([(0, u, v) for u, v in product(range(5), range(2))] +
     [(1, v, w) for v, w in product(range(2), range(3))])

def cycles(g):
    a, b, c = g
    perm = {}
    for tag, u, v in A:
        if tag == 0:
            image = (0, (a + (-1)**b * u) % 5, (b + v) % 2)
        else:
            image = (1, (b + u) % 2, (c + v) % 3)
        perm[tag, u, v] = image
    assert set(perm.values()) == set(A)
    seen, lengths = set(), []
    for p in A:
        if p not in seen:
            n = 0
            while p not in seen:
                seen.add(p)
                n += 1
                p = perm[p]
            lengths.append(n)
    return tuple(sorted(lengths))

@cache
def one_join(lengths):
    # Fixed simplex series is 1/F; the interval weights degree k by k+1.
    # Prism determinant is (1-t)F; joining T contributes another factor U.
    F = prod((one - x**l for l in lengths), start=one)
    B = (U * (one-x) * (F-x*F.diff())).exquo(F)
    expected = [1] + [sum(l for l in lengths if k % l == 0)
                      for k in range(1, 30)] + [15]
    assert B.degree() == 30 and [B.nth(k) for k in range(31)] == expected
    return B

L = {g: cycles(g) for g in G}
B = {g: one_join(L[g]) for g in G}
for a, b, c in G:
    assert B[a,b,c] == B[int(a != 0 and b == 0), b, int(c != 0)]

# Sums of D-character values over (identity, five reflections, four
# nonidentity rotations). Both degree-two irreducibles have rotation sum -2.
Drows = {"1": (1,5,4), "sign": (1,-5,4), "V1": (2,0,-2), "V2": (2,0,-2)}
def dsum(row, c):
    return sum((w * B[a,b,c] for w, (a,b) in
                zip(row, [(0,0), (0,1), (1,0)])), 0*x)

for name, row in Drows.items():
    for q in range(3):
        # The two nonidentity C3 values coincide for B; their conjugate
        # character weights sum to 2 for q=0, and -1 for q=1,2.
        M = (dsum(row,0) + (2 if q == 0 else -1)*dsum(row,1)).exquo_ground(30)
        minima = []
        for copies in (1, 2, 3):
            N = M * U**(copies-1)
            vals = [int(N.nth(i)) for i in range(31 + 29*(copies-1))]
            minima.append(min(vals))
            if (name, q) == ("sign", 0):
                if copies == 1:
                    print("sign in B, degrees 0..30:", vals)
                if copies == 3:
                    print("sign in U^2 B, degrees 0..44:", vals[:45])
                    print("symmetric about 44:", vals == vals[::-1])
                print("copies, minimum, first degree attaining it:",
                      copies, min(vals), vals.index(min(vals)))
        print("irrep, C3 twist, minima for 1/2/3 copies:", name, q, minima)

vol = {g: int(B[g].eval(1) * U.eval(1)**2) for g in G}
assert all(vol[g] == 30**3 * len(L[g]) for g in G)
print("polytope dimension:", len(A)+1 + 3*H.rows - 1)
for c in (0, 1):
    print("C3 exponent, volume on identity/reflection/rotation:",
          c, [vol[a,b,c] for a,b in [(0,0), (0,1), (1,0)]])
print("sign multiplicity forced on the z-fixed D-set:",
      sp.Rational(sum((-1)**b * vol[a,b,1]
                      for a,b in product(range(5), range(2))), 10))
```
