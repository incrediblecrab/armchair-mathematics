```python
from math import isqrt, prod
import warnings
import numpy as np
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.simplefilter("ignore", category=SymPyDeprecationWarning)
x = s.symbols("x")
J = (7, 8, 9)
Q = {}
for r in J:
    P = s.Poly(s.legendre(r, x), x)
    Q[r] = s.Poly.from_list([P.nth(i) for i in range(r, -1, -2)], x
                            ).clear_denoms(convert=True)[1].primitive()[1]

def sc(a):
    return prod(int(l) for l, e in s.factorint(a).items() if e % 2)

H = s.Poly(prod(f.as_expr().subs(x, x*x) for f in Q.values()), x)
assert H.degree() == 22 and H.gcd(H.diff()).degree() == 0
bad = set(map(int, s.factorint(abs(2*H.LC()*H.discriminant()))))
assert max(bad) < 19

D = [sc(f.discriminant()) for f in Q.values()]
N = [sc((-1)**f.degree()*f.TC()*f.LC()) for f in Q.values()]
def span(classes):
    V = {1}
    for a in classes:
        V |= {sc(z*a) for z in V}
    return V

# At T=10 all Q split, and Q7 alone has one square root-value.
# Exactly four independent quadratic conditions remain.
basis = (15, 22, 182, 17)
assert span(D+N) == span(basis) and len(span(basis)) == 16
tables = []
for a in basis:
    mod = 4*a
    tab = np.array([bool(n % 2 and s.jacobi_symbol(a, n) == 1)
                    for n in range(mod)], dtype=bool)
    tables.append((mod, tab))

def all_flipped(r, ps):
    # Simultaneously compute X^((p-1)/2) mod Q_r over each F_p.
    if not ps.size:
        return ps
    f = list(map(int, reversed(Q[r].all_coeffs())))
    d = len(f)-1
    inv = np.fromiter((pow(f[-1], -1, int(p)) for p in ps),
                      dtype=np.int64, count=ps.size)
    red = [(-a*inv) % ps for a in f[:-1]]
    m = (ps-1)//2
    v = [np.ones_like(ps)] + [np.zeros_like(ps) for _ in range(d-1)]
    for bit in reversed(range(int(m.max()).bit_length())):
        t = [np.zeros_like(ps) for _ in range(2*d-1)]
        for i in range(d):
            t[2*i] += v[i]*v[i]
            for j in range(i):
                t[i+j] += 2*v[i]*v[j]
        for k in range(2*d-2, d-1, -1):
            lead = t[k] % ps
            for i in range(d):
                t[k-d+i] += lead*red[i]
        v = [z % ps for z in t[:d]]
        use_x = ((m >> bit) & 1) != 0
        v = [np.where(use_x, ((v[i-1] if i else 0)+v[-1]*red[i]) % ps, v[i])
             for i in range(d)]
    ok = v[0] == ps-1
    for z in v[1:]:
        ok &= z == 0
    return ps[ok]

def roots(r, p):
    fs = Q[r].set_modulus(p).factor_list()[1]
    linear = sorted(-int(g.TC())*pow(int(g.LC()), -1, p) % p
                    for g, e in fs if g.degree() == e == 1)
    return linear, [a for a in linear if pow(a, (p-1)//2, p) == p-1]

limit = 300_000_000
assert 8*limit**2 < 2**63  # convolution plus all modular reduction additions
base_primes = list(map(int, s.primerange(3, isqrt(limit)+1)))
width = 2**21
found = None
for lo in range(19, limit+1, width):
    hi = min(lo+width, limit+1)
    sieve = np.ones((hi-lo+1)//2, dtype=bool)
    for l in base_primes:
        if l*l >= hi:
            break
        a = max(l*l, ((lo+l-1)//l)*l)
        if a % 2 == 0:
            a += l
        sieve[(a-lo)//2::l] = False
    ps = lo + 2*np.flatnonzero(sieve).astype(np.int64)
    for mod, tab in tables:
        ps = ps[tab[ps % mod]]
    for p0 in all_flipped(8, all_flipped(9, ps)):
        p = int(p0)
        if len(roots(7, p)[1]) != 2:
            continue
        data = {r: roots(r, p) for r in J}
        covered = set().union(*(v[1] for v in data.values()))
        assert len(covered) == 10
        found = p
        print("least admissible maximizing p, T, m:", p, len(covered), (p-1)//2)
        print("rank: (all rational roots, nonresidue roots):", data, flush=True)
        break
    if found:
        break
if found is None:
    print("No good maximizing prime in [19,", limit, "]")
```
