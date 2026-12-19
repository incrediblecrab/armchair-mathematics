```python
from math import comb
from fractions import Fraction
import numpy as np
from sympy import Poly, ZZ, primerange, symbols
from sympy.polys.galoistools import gf_pow_mod

Y = symbols("Y")
upper = 16384

def row(r):
    # Rodrigues' formula for 2^r Q_r.
    return Poly.from_list(
        [(-1)**j * comb(r, j) * comb(2*r-2*j, r)
         for j in range(r//2+1)], gens=Y, domain=ZZ)

q = {r: row(r) for r in range(2, 7)}
def bad_integer(R):
    f = Poly(Y, Y, domain=ZZ)
    for r in range(2, R+1):
        f *= q[r]
    return int(f.LC() * f.discriminant())

def signature(ell, p):
    def chi(a):
        return pow(a, (p-1)//2, p)
    if ell == 3:
        return chi(3) == p-1
    if chi(3) != 1 or chi(105) != p-1:
        return False
    if ell == 5:
        # P2 splits, the nonzero P3 roots are exchanged, P4 is irreducible.
        # For an irreducible Q4, its root is nonsquare over F_{p^2}
        # exactly when its norm 3/35 is nonsquare over F_p.
        return chi(15) == p-1 and chi(30) == p-1
    # P2,P3 split; Q4 has one square and one nonsquare root;
    # P5/X is irreducible; Q6 must divide Y^m+1.
    if chi(15) != 1 or chi(30) != 1 or chi(70) != p-1:
        return False
    f = [int(a) % p for a in q[6].all_coeffs()]
    return gf_pow_mod([1, 0], (p-1)//2, f, p, ZZ) == [p-1]

def full_certificate(ell, p):
    s, R, m = (ell-1)//2, ell-1, (p-1)//2
    square = np.zeros(p, dtype=bool)
    t = np.arange(m+1, dtype=np.int64)
    square[t*t % p] = True
    y = np.flatnonzero(~square).astype(np.int64)
    prev = np.ones_like(y)
    cur = prev.copy()
    hit = np.zeros(m, dtype=bool)
    for r in range(1, m):
        inv = pow(r+1, -1, p)
        a, b = (2*r+1)*inv % p, r*inv % p
        lead = a*y if r % 2 else a
        prev, cur = cur, (lead*cur - b*prev) % p
        zeros = cur == 0
        if r+1 <= R:
            k = r+1-s
            assert np.count_nonzero(zeros) == (k if k > 0 and k % 2 else 0)
            assert not (hit & zeros).any()
        hit |= zeros
    idx = np.flatnonzero(~hit)
    if not len(idx):
        return 0, None, None
    c = int(y[idx[0]])
    # Independently certify the survivor using T_r=r! Q_r:
    # product(T_r)/product(r!) must be nonzero.
    v, w, fact, num, den = 1, 1, 1, 1, 1
    for r in range(1, m):
        v, w = w, ((2*r+1)*(c if r%2 else 1)*w - r*r*v) % p
        fact = fact*(r+1) % p
        num, den = num*w % p, den*fact % p
    prod = num*pow(den, -1, p) % p
    assert pow(c, m, p) == p-1 and prod != 0
    return len(idx), c, prod

for ell, bound in [(3, 1024), (5, upper), (7, upper)]:
    R = ell-1
    bad = bad_integer(R)
    pairs = []
    for p in map(int, primerange(2*R+1, bound+1)):
        if bad % p and signature(ell, p):
            U, c, prod = full_certificate(ell, p)
            pairs.append((p, (p-1)//2, U, c, prod))
    counts = [Fraction(u, m) for _, m, u, _, _ in pairs]
    print(dict(ell=ell, bound=bound, signed_matches=len(pairs),
               counterexamples=[p for p, m, u, c, prod in pairs if not u],
               first=pairs[0], last=pairs[-1],
               smallest_U_over_m=pairs[counts.index(min(counts))],
               largest_U_over_m=pairs[counts.index(max(counts))],
               sum_U=sum(x[2] for x in pairs), sum_m=sum(x[1] for x in pairs)),
          flush=True)
    if ell == 7:
        print("ell=7 matches as (p,m,U_m,c,product):", pairs, flush=True)
```
