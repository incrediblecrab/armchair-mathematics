```python
from collections import Counter
from itertools import accumulate
from math import comb, prod
import sympy as sp

# Bits 0..8 are parallel copies of p; 9..11 and 12..14 are private branches.
n = 15
E = (1 << n) - 1
blocks = (511, 7 << 9, 7 << 12)
def counts(S):
    return tuple((S & b).bit_count() for b in blocks)

def rank_N(S):
    c, a, b = counts(S)
    k = int(c > 0) + a + b
    return min(3 if a and b else 2, k)

rn = [rank_N(S) for S in range(E + 1)]
flat_counts = Counter()
rank = {}
for S in range(E + 1):
    q = S
    while q:
        bit = q & -q
        if rn[S ^ bit] != rn[S]:
            break
        q ^= bit
    else:
        F = E ^ S
        t = counts(F)
        r = F.bit_count() - 3 + rn[S]
        assert rank.setdefault(t, r) == r
        flat_counts[t] += 1

types = sorted(flat_counts, key=lambda t: (sum(t), t))
assert all(flat_counts[t] == prod(comb(b, a) for b, a in zip((9,3,3), t)) for t in types)
byrank = Counter()
for t in types:
    byrank[rank[t]] += flat_counts[t]
print("labelled flats by rank:", [byrank[i] for i in range(13)])
print("total flats, orbit types:", sum(flat_counts.values()), len(types))

# A column j sums over lower flats of each type in a fixed flat of type j.
# Ordinary matrix products then implement incidence convolution exactly.
Z, mu, H = [], [], []
for j, t in enumerate(types):
    lower = {i: prod(comb(v, u) for u, v in zip(s, t))
             for i, s in enumerate(types[:j]) if all(u <= v for u, v in zip(s, t))}
    Z.append({**lower, j: 1})
    muj = {j: 1}
    h = [0] * max(1, rank[t])
    if not lower:
        assert j == 0 and rank[t] == 0
        h[0] = 1
    for i in lower:
        ri = rank[types[i]]
        d = rank[t] - ri
        # Coefficients of chi^rev = mu^rev * zeta, except its top coefficient.
        mass = [0] * d
        for k, zkj in lower.items():
            mik = mu[k].get(i, 0)
            if mik:
                mass[rank[types[k]] - ri] += mik * zkj
        muj[i] = -sum(mass)  # (mu * zeta)[i,j] = 0
        sign = (-1)**(d + 1)
        for ell, prefix in enumerate(accumulate(mass)):
            for a, v in enumerate(H[i]):
                h[a + ell] += v * sign * prefix
    mu.append(muj)
    H.append(h)

h = H[-1]
assert types[-1] == (9,3,3) and len(h) == 12 and h == h[::-1]
assert h[0] == mu[-1][0]
print("H*, ascending:", h)
x = sp.symbols("x")
def poly(a):
    return sp.Poly.from_list(list(reversed(a)), x, domain=sp.QQ)
def sturm_certificate(p):
    s = p.sqf_part().sturm()
    signs = [
        [int(sp.sign(q.LC())) * (-1)**q.degree() for q in s],
        [int(sp.sign(q.eval(0))) for q in s],
        [int(sp.sign(q.LC())) for q in s],
    ]
    def variations(v):
        v = [k for k in v if k]
        return sum(a != b for a,b in zip(v,v[1:]))
    return p.sqf_part().degree(), signs, list(map(variations, signs))
print("H squarefree degree, Sturm signs and variations at -inf, 0, +inf:",
      sturm_certificate(poly(h)))

D = len(h) - 1
g = []
for k in range(D//2 + 1):
    g.append(h[k] - sum(g[i]*comb(D-2*i, k-i) for i in range(k)))
print("gamma, ascending:", g)
print("gamma root isolators with multiplicities:", poly(g).intervals(eps=sp.Rational(1,10**6)))
```
