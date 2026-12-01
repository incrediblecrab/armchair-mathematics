```python
from math import comb
from collections import Counter
import sympy as sp

t = sp.Symbol("t")

def flag_gamma(r, flags):
    D = r - 1
    beta = flags.copy()
    for i in range(D):
        bit = 1 << i
        for mask in range(1 << D):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    gamma = [0] * (D // 2 + 1)
    for S in range(1 << (D - 1)):
        if not (S & (S << 1)):
            gamma[S.bit_count()] += beta[((1 << D) - 1) ^ S]
    return gamma

def spike(r):
    D = r - 1
    flags, delta = [], []
    for mask in range(1 << D):
        p, legs, i = 1, 0, 0
        local, m = 1, 0
        for j in range(1, r):
            if not (mask & (1 << (j - 1))):
                continue
            # At rank j, a whole-leg flat uses j-1 legs.
            newlegs = legs * comb(r - i + 1, j - i)
            if j >= 2:
                newlegs += p * comb(r - i, j - 1 - i)
            if j < D:
                newp = p * comb(r - i, j - i) * 2**(j - i)
                local *= comb(r - m, j - m)
                m = j
            else:
                newp = p * 2**(r - i - 1)  # odd full transversals
            p, legs, i = newp, newlegs, j
        flags.append(p + legs)
        delta.append(local * (r - m - 1) if mask & (1 << (D - 1)) else 0)
    return flag_gamma(r, flags), flag_gamma(r, delta)

def lift(gamma, D):
    return [sum(c * comb(D - 2*j, i - j) for j, c in enumerate(gamma)
                if j <= i <= D - j) for i in range(D + 1)]

def eulerian(r):
    a = [1]
    for n in range(2, r + 1):
        a.append(0)
        a = [(j + 1)*a[j] + ((n - j)*a[j-1] if j else 0) for j in range(n)]
    return a

def poly(a):
    return sp.Poly.from_list(a[::-1], gens=t, domain=sp.QQ)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm_data(p):
    q = p.sqf_part()
    seq = q.sturm()
    signs = [int(sp.sign(f.LC())) for f in seq]
    return (q.degree(),
            variations([s * (-1)**f.degree() for f, s in zip(seq, signs)]),
            variations([int(sp.sign(f.eval(0))) for f in seq]),
            variations(signs))

def separators(f, h):
    roots = []
    for p in (f, h):
        intervals = p.intervals(eps=sp.Rational(1, 10**12))
        if len(intervals) != p.degree() or any(m != 1 for _, m in intervals):
            return None
        roots.append([ab for ab, _ in intervals])
    points = []
    for i in range(f.degree() - 1):
        lo = max(a[i][1] for a in roots)
        hi = min(a[i+1][0] for a in roots)
        if lo >= hi:
            return None
        d = 1
        while True:
            z = sp.Rational(int(sp.ceiling(d*hi)) - 1, d)
            if lo < z < hi:
                break
            d += 1
        points.append(z)
    for p in (f, h):
        s = [(-1)**p.degree() * int(sp.sign(p.LC()))]
        s += [int(sp.sign(p.eval(z))) for z in points + [0]]
        assert variations(s) == p.degree() and all(s)
    return points

for r in range(7, 13):
    D, K = r - 1, 2**(r - 1)
    base, step = spike(r)
    H0 = lift(base, D)
    assert lift(step, D) == eulerian(r)
    print("r =", r, "Gamma0 =", base, "Gamma step =", step,
          "H0 through middle =", H0[:D//2 + 1], flush=True)
    stats = Counter()
    for k in range(K + 1):
        a = [u + k*v for u, v in zip(base, step)]
        assert all(c > 0 for c in a)
        p = poly(a)
        data = sturm_data(p)
        stats[data] += 1
        deg, vminus, vzero, vplus = data
        if vminus - vzero < deg:
            print("COUNTEREXAMPLE r,k =", r, k, "Gamma =", a,
                  "H* =", lift(a, D), "Sturm =", data, flush=True)
            break
    print("counts by (sqfree degree,V(-inf),V(0),V(+inf)) =", dict(stats))
    f, h = poly(base), poly(step)
    print("common separators for base and last endpoint:", separators(f, f + K*h))
    print("common separators for base and increment:", separators(f, h), flush=True)
```
