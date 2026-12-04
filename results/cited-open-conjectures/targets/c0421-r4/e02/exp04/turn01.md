```python
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np
from sympy import Poly, Symbol, isprime, primerange

T = Symbol("T")
bound = 16384
start = monotonic()

def q_certificate(p, c):
    m = (p - 1) // 2
    assert pow(c, m, p) == p - 1
    a = b = W = 1
    for r in range(2, m + 1):
        k = c if r % 2 == 0 else 1
        a, b = b, ((2*r-1)*k*b - (r-1)*a) * pow(r, -1, p) % p
        if not b:
            return r, 0
        W = W*b % p
    return None, W

def scan(p, ell):
    m = ell - 1
    sq = np.zeros(p, dtype=bool)
    z = np.arange(m + 1, dtype=np.int64)
    sq[z*z % p] = True
    z = np.arange(p, dtype=np.int64)
    # One s=t+t^{-1} per irreducible quadratic T^2-sT+1.
    s = z[~sq[(z*z-4) % p]]
    E = sq[(s+2) % p]  # chi(s+2)=t^{-ell}, so True means order ell.
    assert len(s) == m and int(E.sum()) == m//2
    inv = np.array([0] + [pow(j, -1, p) for j in range(1, p)], dtype=np.int64)
    u = (s-2)*inv[(s+2) % p] % p
    c = inv[u]
    assert len(np.unique(c)) == m and not sq[c].any()

    # Factorwise gcd: a factor is removed on its first zero.
    # D_r = r! H_r(t)/(1+t)^r; (1-t)^2/(1+t)^2 = u = 1/c.
    a = np.ones(m, dtype=np.int64)
    b = a.copy()
    hits = np.zeros(m, dtype=np.int32)
    if p <= 73:
        G = [Poly.from_list([1]*ell, T, modulus=p),
             Poly.from_list([(-1)**j for j in range(ell)], T, modulus=p)]
    for r in range(2, m + 1):
        a, b = b, ((2*r-1)*b - ((r-1)**2 % p)*u*a) % p
        hits += b == 0
        if p <= 73:
            H = Poly.from_list([comb(r,j)**2 % p for j in range(r+1)], T, modulus=p)
            for i, mask in enumerate((E, ~E)):
                G[i] = G[i].exquo(G[i].gcd(H))
                assert G[i].degree() == 2*np.count_nonzero(mask & (hits == 0))

    alive = hits == 0
    S = tuple(int(np.count_nonzero(mask & alive)) for mask in (E, ~E))
    I = tuple(int(hits[mask].sum()) for mask in (E, ~E))
    witnesses = []
    for mask in (E, ~E):
        ids = np.flatnonzero(mask & alive)
        if not len(ids):
            witnesses.append(None)
            continue
        j = ids[np.argmin(c[ids])]
        cj = int(c[j])
        zero, W = q_certificate(p, cj)
        assert zero is None and W != 0
        witnesses.append((int(s[j]), cj, W))
    if S == (0, 0):
        table = [(int(v), q_certificate(p, int(v))[0]) for v in sorted(c)]
        assert all(r is not None for _, r in table)
        print("COUNTEREXAMPLE (p,ell,c-to-first-rank)", p, ell, table, flush=True)
    return (p, m//2, *S, *I, witnesses)

rows = [scan(2*ell-1, ell) for ell in primerange(3, (bound+1)//2+1)
        if 2*ell-1 <= bound and isprime(2*ell-1)]

print("row=(p, initial factors per sector, S_ell, S_2ell, I_ell, I_2ell,"
      " witnesses [(trace,c,product Q_r(c) mod p), ...])")
for low, high in [(0,2048), (2048,8192), (8192,bound), (0,bound)]:
    group = [v for v in rows if low < v[0] <= high]
    print("band", (low,high), "primes", len(group),
          "sum(capacity per sector,S_ell,S_2ell,I_ell,I_2ell)",
          tuple(sum(v[j] for v in group) for j in range(1,6)),
          "empty-sector counts", tuple(sum(v[j] == 0 for v in group) for j in (2,3)),
          "both incidence budgets sufficient", sum(min(v[4:6]) >= v[1] for v in group))
    raw = min(group, key=lambda v: (max(v[2:4]), v[0]))
    relative = min(group, key=lambda v: (Fraction(max(v[2:4]),v[1]), v[0]))
    print("min larger residual degree", 2*max(raw[2:4]), raw)
    print("min larger surviving fraction", Fraction(max(relative[2:4]),relative[1]), relative)
print("largest prime", rows[-1], "elapsed seconds", round(monotonic()-start,1))
```
