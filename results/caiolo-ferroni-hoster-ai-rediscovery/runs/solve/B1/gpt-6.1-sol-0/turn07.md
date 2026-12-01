```python
from math import comb
from functools import lru_cache
import sympy as sp

z = sp.symbols("z")

def gaussian(d, k, q):
    if k < 0 or k > d:
        return 0
    u = v = 1
    for j in range(k):
        u *= q**(d-j)-1
        v *= q**(k-j)-1
    return u//v

def rank5_gamma(q, N):
    @lru_cache(None)
    def alpha(d, n, mask):
        if not mask:
            return 1
        s = mask.bit_length()
        return sum(
            gaussian(d, i, q)*comb(n, s-i)*alpha(i, s-i, mask^(1 << (s-1)))
            for i in range(max(0, s-n), min(d, s)+1)
        )
    flags = [
        alpha(8, N, S) +
        (N*q**12*(alpha(4, 1, S^8)-alpha(4, 1, S)) if S & 8 else 0)
        for S in range(16)
    ]
    beta = flags[:]
    for j in range(4):
        for S in range(16):
            if S >> j & 1:
                beta[S] -= beta[S^(1 << j)]
    assert min(beta) >= 0
    return [beta[15], beta[14]+beta[13]+beta[11], beta[10]]

first = None
for q in range(2, 98):
    if len(sp.factorint(q)) != 1:
        continue
    bad = []
    for num in range(1, 21):
        N = max(1, q**4*num//20)
        g = rank5_gamma(q, N)
        if g[1]**2 < 4*g[0]*g[2]:
            bad.append(N)
    if bad:
        first = q
        print("First sampled prime power:", q,
              "bad sampled N range:", min(bad), max(bad), flush=True)
        break

q = first
polys = [
    sp.interpolate([(N, rank5_gamma(q, N)[i]) for N in range(1, 6)], z).expand()
    for i in range(3)
]
assert all(
    int(polys[i].subs(z, N)) == rank5_gamma(q, N)[i]
    for N in (7, 101, q**4) for i in range(3)
)
D = sp.Poly(polys[1]**2-4*polys[0]*polys[2], z)
print("q =", q, "gamma polynomials in N:", [sp.factor(p) for p in polys])
print("Discriminant factorization:", sp.factor(D.as_expr()))
intervals = sp.polys.polytools.intervals(D, eps=sp.Rational(1, 100))
print("Discriminant root isolations:", intervals)

candidates = {1, q**4}
for (lo, hi), multiplicity in intervals:
    for endpoint in (lo, hi):
        for offset in range(-2, 4):
            N = int(sp.floor(endpoint)) + offset
            if 1 <= N <= q**4:
                candidates.add(N)
small = min(N for N in candidates if D.eval(N) < 0)
g = rank5_gamma(q, small)
H = [g[0], 4*g[0]+g[1], 6*g[0]+2*g[1]+g[2], 4*g[0]+g[1], g[0]]
print("Smallest N for this q:", small, "q**4 =", q**4)
print("gamma =", g)
print("H =", H)
print("gamma discriminant =", g[1]**2-4*g[0]*g[2])
print("ground set size =", (q**8-1)//(q-1)+small)
```
