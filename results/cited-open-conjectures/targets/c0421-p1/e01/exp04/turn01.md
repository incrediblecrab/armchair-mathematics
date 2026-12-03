```python
from math import comb, prod
import numpy as np
from sympy import Poly, Symbol, primerange

x = Symbol("x")

def numerator(r, squared=False):
    # 2^r P_r(x), or 2^r Q_r(x) after stripping parity.
    return Poly.from_dict({
        ((r - 2*k)//(2 if squared else 1),):
        (-1)**k * comb(r, k) * comb(2*r - 2*k, r)
        for k in range(r//2 + 1)
    }, x)

P = [numerator(r) for r in range(97)]
local_pairs = 0
for ell in primerange(3, 98):
    n = (ell - 1)//2
    for s in range(n + 1):
        f = P[s].set_modulus(ell)
        assert f.degree() == s and f.gcd(f.diff()).degree() == 0
    for j in range(1, n + 1):
        r, s = n + j, n - j
        assert (P[r] - P[s].mul_ground(2**(r-s))).set_modulus(ell).is_zero
        assert int(P[r].LC()) % (ell*ell) != 0
        assert int(P[r].LC()) % ell == 0
        local_pairs += 1
print("Local reduction, separability, and Newton edge verified:",
      local_pairs, "(ell,j) pairs, all odd primes ell <= 97")

def expected(n, r):
    # (degree of irreducible Q-factor, character of norm of its root)
    if r <= n:
        return [(1, 1)]*(r//2)
    j = r - n
    k = j & -j
    return sorted([(1, 1)]*((n-j)//2) + [(k, -1)]*(j//k))

def chi(a, p):
    b = pow(int(a) % p, (p-1)//2, p)
    return -1 if b == p-1 else b

def full_check(p, R, target):
    m = (p-1)//2
    is_nr = np.ones(p, dtype=bool)
    t = np.arange(m+1, dtype=np.int64)
    is_nr[t*t % p] = False
    nr = np.flatnonzero(is_nr)
    assert len(nr) == m
    a = np.ones(m, dtype=np.int64)
    b = a.copy()
    hit = np.zeros(m, dtype=bool)
    rows = {}
    stop = m if p <= 12000 else R
    for r in range(1, stop):
        z = ((2*r+1)*b % p * (nr if r & 1 else 1) - r*a) % p
        a, b = b, z * pow(r+1, -1, p) % p
        zeros = b == 0
        if r+1 <= R and np.any(zeros):
            rows[r+1] = nr[zeros].tolist()
        hit |= zeros
        if r+1 == R:
            T = sum(map(len, rows.values()))
            H = m - int(hit.sum())
            E = T - (m-H)
            assert (T, E) == (target, 0)
            print("  prefix nonresidues by row:", rows, "T,E,H =", (T,E,H))
    if stop == m:
        print("  H_m =", int((~hit).sum()))
    for v in nr[~hit]:
        c = int(v)
        a = b = h = 1
        for r in range(1, m):
            a, b = b, ((2*r+1)*(c if r & 1 else 1)*b-r*a)*pow(r+1,-1,p) % p
            h = h*b % p
            if h == 0:
                break
        if h:
            print("  full witness (c, c^m, product Q_0..Q_m) mod p:",
                  (c, pow(c,m,p), h))
            return
    assert stop == m
    print("  COUNTEREXAMPLE p =", p)
    cert = {}
    for v in nr:
        c = int(v)
        a = b = 1
        for r in range(1, m):
            a, b = b, ((2*r+1)*(c if r & 1 else 1)*b-r*a)*pow(r+1,-1,p) % p
            if b == 0:
                cert[c] = r+1
                break
    assert len(cert) == m
    print("  first vanishing row per nonresidue:", cert)

for ell in (3, 5, 7):
    n = (ell-1)//2
    R = 2*n
    Q = [numerator(r, True).primitive()[1] for r in range(R+1)]
    U = prod(Q[2:])
    bad = int(U.LC()*U.TC()*U.discriminant())
    assert bad != 0
    shapes = {r: expected(n,r) for r in range(2,R+1)}
    filters = []
    for r, shape in shapes.items():
        f = Q[r]
        d = f.degree()
        filters.extend([
            (int((-1)**d*f.TC()*f.LC()), prod(sign for _, sign in shape)),
            (int(f.discriminant()), (-1)**(d-len(shape)))
        ])
    for p in primerange(4*n+1, 200001):
        if bad % p == 0 or any(chi(a,p) != s for a,s in filters):
            continue
        actual = {}
        for r, shape in shapes.items():
            factors = Q[r].set_modulus(p).factor_list()[1]
            actual[r] = sorted(
                (g.degree(), chi((-1)**g.degree()*g.TC()*g.LC(), p))
                for g, e in factors for _ in range(e)
            )
            if actual[r] != shape:
                break
        else:
            print("ell,n,p =", (ell,n,p), "signed Q-factor degrees:", actual)
            full_check(p, R, ((n+1)//2)**2)
            break
    else:
        print("ell =", ell, "no full signed-profile match at p <= 200000")
```
