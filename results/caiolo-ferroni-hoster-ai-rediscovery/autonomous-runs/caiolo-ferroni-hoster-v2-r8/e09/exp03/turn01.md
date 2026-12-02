```python
from itertools import product
from functools import cache
from math import comb, prod
import sympy as sp

s = sp.Symbol("s")
S = sp.Poly(s, s, domain=sp.QQ)
one = S**0
zero = 0 * S

def le(u, v):
    return all(a <= b for a, b in zip(u, v))

def between(u, w, v):
    return prod(comb(b-a, k-a) for a, k, b in zip(u, w, v))

def orbit(c, m, strict=False):
    R = sum(c)
    d = tuple(c[i]+c[i+1] for i in range(3))
    hall = []
    for J in range(8):
        pools = J | (J << 1)
        hall.append((sum(c[p] for p in range(4) if pools >> p & 1),
                     tuple(i for i in range(3) if not (J >> i & 1))))

    @cache
    def rank(u):
        h = min(n + sum(u[i] for i in outside) for n, outside in hall)
        slots = list(c)
        matched = 0
        for i, count in enumerate(u):
            for j in (i, i+1):
                take = min(count, slots[j])
                count -= take
                slots[j] -= take
                matched += take
        assert h == matched
        return h

    flats = []
    for u in product(*(list(range(di)) + [mi] for di, mi in zip(d, m))):
        if all(rank(u[:i]+(u[i]+1,)+u[i+1:]) > rank(u)
               for i in range(3) if u[i] < m[i]):
            flats.append(u)
    flats.sort(key=rank)
    assert flats[0] == (0,0,0) and flats[-1] == m and rank(m) == R
    H = {m: [1]}
    for u in reversed(flats[:-1]):
        n = R-rank(u)
        h = [0]*n + [(-1)**n]
        for v in H:
            if not le(u, v):
                continue
            g = rank(v)-rank(u)
            mult = (-1)**g * between(u, v, m)
            for i, a in enumerate(H[v]):
                for j in range(g+1):
                    h[i+j] -= mult*a
        assert h.pop() == 0 and h == h[::-1]
        H[u] = h

    if strict:
        # Independent inverse: compute fixed-interval Mobius numbers, divide
        # the signed reversed characteristic kernel by x-1, and sum chains.
        K = {m: [1]}
        for u in reversed(flats[:-1]):
            mu = {u: 1}
            h = [0]*(R-rank(u))
            for v in flats:
                if v == u or not le(u, v):
                    continue
                g = rank(v)-rank(u)
                a = [0]*(g+1)
                for w, b in mu.items():
                    if le(w, v):
                        a[rank(w)-rank(u)] += b*between(u, w, v)
                a[g] = mu[v] = -sum(a)
                mult = (-1)**g * between(u, v, m)
                partial = 0
                for j in range(g):
                    partial -= a[j]
                    for i, b in enumerate(K[v]):
                        h[i+j] += mult*partial*b
            assert h == H[u]
            K[u] = h

    residual = H[(0,0,0)].copy()
    gamma = []
    for k in range((R-1)//2+1):
        a = residual[k]
        gamma.append(a)
        for j in range(R-2*k):
            residual[k+j] -= a*comb(R-1-2*k, j)
    assert not any(residual)
    return tuple(gamma), len(flats)

def interpolate(values):
    p, basis = zero, one
    for k in range(len(values)):
        p += values[0]*basis
        values = [b-a for a,b in zip(values, values[1:])]
        basis = ((S-k)*basis).mul_ground(sp.Rational(1,k+1))
    return p

def disc(G):
    if len(G) == 3:
        a,b,c = G
        return b*b-4*a*c
    a,b,c,d = G
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def zeros_in_t(p):
    _, integer_poly = p.shift(-5).clear_denoms(convert=True)
    return integer_poly.intervals(eps=sp.Rational(1,32))

for c, ray in product(((1,2,2,1), (1,3,2,1)), (0,1)):
    def sizes(t):
        return (t,t*t,2*t) if ray == 0 else (t*t,t,2*t)
    data = [orbit(c, sizes(t), strict=(t == 5)) for t in range(5,20)]
    rows = [g for g,n in data]
    assert len({n for g,n in data}) == 1
    G = [interpolate(list(col)) for col in zip(*rows[:14])]
    assert tuple(p.eval(14) for p in G) == rows[14]  # held-out t=19
    D = disc(G)
    print("\nc =", c, "quadratic type =", 2-ray, "flat orbits =", data[0][1])
    print("Gamma(5) ascending =", rows[0], "disc(5) =", D.eval(0))
    print("Gamma coefficient polynomials, ascending in t (denominator, numerators):")
    for p in G:
        den, num = p.shift(-5).clear_denoms(convert=True)
        print(int(den), tuple(reversed(num.all_coeffs())))
    print("degrees in t =", [p.degree() for p in G], "disc degree =", D.degree())
    print("minimum ordinary coefficient after t=5+s, for each gamma_k and D:")
    print([min(p.all_coeffs()) for p in [*G,D]])
    print("all real t-root intervals (multiplicity) of leading gamma coefficient:",
          zeros_in_t(G[-1]))
    print("all real t-root intervals (multiplicity) of discriminant:",
          zeros_in_t(D), flush=True)
```
