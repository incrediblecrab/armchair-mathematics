```python
from math import comb
from fractions import Fraction
import numpy as np
from sympy import primerange, ZZ
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_rem, gf_sub

# Q4=(35Y^2-30Y+3)/8. Its splitting field supplies sqrt(30);
# sqrt(3), sqrt(5) are already supplied by P2,P3. Thus sqrt(2)
# is fixed by inertia at every odd ell for which R>=4.
disc4 = (-30)**2 - 4*35*3
assert Fraction(disc4, 3*5) == 2*4**2

limit = 2_000_000
primes = np.fromiter(primerange(3, limit+1), dtype=np.int64)
def char_pool(ell):
    R = ell-1
    pool = primes[primes > 2*R]
    if R >= 4:
        pool = pool[np.isin(pool % 8, (1, 7))]
    for q in map(int, primerange(3, 2*R)):
        qr = np.zeros(q, dtype=bool)
        u = np.arange(1, q, dtype=np.int64)
        qr[u*u % q] = True
        pos = qr[pool % q]
        if q % 4 == 3:
            pos ^= (pool % 4 == 3)
        pool = pool[pos if q != ell else ~pos]
    return pool

# 2^r Q_r in descending powers, from Rodrigues' formula.
def coeffs(r):
    return [(-1)**j * comb(r,j) * comb(2*r-2*j,r)
            for j in range(r//2+1)]

X = [1, 0]
def pattern(f, p, fixed, h):
    # Exactly 'fixed' linear roots, all others in cycles of length h
    # (a power of two); for h=1 all roots must be linear.
    x = gf_rem(X, f, p, ZZ)
    def diff(j):
        return gf_sub(gf_pow_mod(x, p**j, f, p, ZZ), x, p, ZZ)
    d = diff(1)
    if h == 1:
        return not d
    if len(gf_gcd(f, d, p, ZZ))-1 != fixed:
        return False
    if h > 2 and len(gf_gcd(f, diff(h//2), p, ZZ))-1 != fixed:
        return False
    return not diff(h)

def signature(ell, p):
    s = (ell-1)//2
    earlier = []
    for r in range(2, ell):
        k = max(0, r-s)
        good = (r-2*k)//2
        h = 2*(k & -k) if k else 1
        q = [a % p for a in coeffs(r)]
        f = [0]*(2*len(q)-1)
        f[::2] = q
        if not pattern(q, p, good, max(1,h//2)):
            return False
        if not pattern(f, p, 2*good, h):
            return False
        if any(len(gf_gcd(q, g, p, ZZ)) > 1 for g in earlier):
            return False
        earlier.append(q)
    return True

def evaluate(ell, p):
    m, R = (p-1)//2, ell-1
    # Full counts for manageable p, otherwise an exact survivor certificate.
    if p <= 20000:
        square = np.zeros(p, dtype=bool)
        u = np.arange(m+1, dtype=np.int64)
        square[u*u % p] = True
        ys = np.flatnonzero(~square).astype(np.int64)
    else:
        ys = np.array([a for a in range(1, 300) if pow(a,m,p)==p-1],
                      dtype=np.int64)
    a = np.ones_like(ys)
    b = a.copy()
    prod = a.copy()
    rows = []
    for r in range(1, m):
        v = pow(r+1,-1,p)
        lead = (2*r+1)*v % p
        if r & 1:
            lead = (lead*ys) % p
        a, b = b, (lead*b - (r*v % p)*a) % p
        prod = prod*b % p
        if r+1 <= R and p <= 20000:
            rows.append((r+1,ys[b==0].tolist()))
    idx = np.flatnonzero(prod)
    return dict(prefix_nonempty=[z for z in rows if z[1]],
                U_m=int(len(idx)) if len(ys)==m else None,
                witness=(int(ys[idx[0]]),int(prod[idx[0]])) if len(idx) else None)

for ell in (3,5,7,11,13,17,19):
    pool = char_pool(ell)
    H = ((ell+1)//4)**2
    if ell >= 5 and pool.size:
        # ell is the least positive nonresidue. For t=ceil(p/ell),
        # 0<t*ell-p<ell, hence t is also a nonresidue and t>=ell.
        t = (pool+ell-1)//ell
        assert np.all(t >= ell) and np.all(pool > ell*(ell-1))
    first = next((int(p) for p in pool if signature(ell,int(p))), None)
    print(dict(ell=ell, H=H, character_passes=len(pool),
               first_character_pass=int(pool[0]) if len(pool) else None,
               first_signed_cycle_match=first), flush=True)
    if first is not None:
        print(evaluate(ell,first), flush=True)
```
