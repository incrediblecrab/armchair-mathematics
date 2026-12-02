```python
from collections import defaultdict
from functools import cache
from math import comb
import sympy as S

# For a zero-sum integer vector let T be its positive mass, and let
# p_j,n_j be its positive and negative masses in part j.
# Membership in mP requires T <= m and p_j+n_j <= m: each edge vector
# satisfies these bounds at m=1, and the functions are convex.
# Conversely, match the T positive units to negative units in OTHER parts.
# By Hall's deficiency formula, a maximum matching leaves
# D=max(0,max_j(p_j+n_j-T)) pairs unmatched: a set meeting two supply
# parts sees every demand unit, and a set in part j sees T-n_j units.
# Route remaining pairs in at most two edges each. This writes the vector
# as a sum of at most T+D edge vectors, proving sufficiency since 0 is in P.

@cache
def block(a, m):
    # Count labeled coordinate tuples by their positive and negative masses.
    ways = {(0, 0): 1}
    for _ in range(a):
        nxt = defaultdict(int)
        for (p, n), w in ways.items():
            nxt[p, n] += w
            for v in range(1, m - p - n + 1):
                nxt[p + v, n] += w
                nxt[p, n + v] += w
        ways = nxt
    return ways

def lattice_count(parts, m):
    ways = {(0, 0): 1}
    for a in parts:
        nxt = defaultdict(int)
        for (p, n), w in ways.items():
            for (q, r), v in block(a, m).items():
                if p + q <= m and n + r <= m:
                    nxt[p + q, n + r] += w * v
        ways = nxt
    return sum(ways.get((t, t), 0) for t in range(m + 1))

u, y = S.symbols("u y")
def reconstruct(counts):
    # Newton interpolation of H((u-1)/2), using every count.
    row = counts[:]
    h, basis = S.Poly(0, u, domain=S.QQ), S.Poly(1, u, domain=S.QQ)
    for k in range(len(counts)):
        h += row[0] * basis
        row = [b-a for a, b in zip(row, row[1:])]
        basis *= S.Poly((u-1-2*k)/(2*(k+1)), u, domain=S.QQ)
    d = len(counts) - 1
    assert h.degree() == d
    assert all(h.nth(k) == 0 for k in range(1-d%2, d+1, 2))
    raw = S.Poly(sum((-y)**j * h.nth(2*j+d%2) for j in range(d//2+1)), y)
    F = raw.clear_denoms(convert=True)[1].primitive()[1]
    if F.LC() < 0:
        F = -F
    for m, v in enumerate(counts):
        z = 2*m+1
        assert z**(d%2)*F.eval(-z*z) == v*F.eval(-1)
    return F

def sturm(F):
    p = F.set_domain(S.QQ)
    seq = [p, p.diff()]
    while not (r := -seq[-2].rem(seq[-1])).is_zero:
        seq.append(r)
    return seq

for name, parts in [('A',(3,3,3,3)), ('B',(3,3,3,3,2)), ('C',(3,3,3,2,2))]:
    d = sum(parts)-1  # connected: edge differences span the zero-sum hyperplane
    counts = [lattice_count(parts, m) for m in range(d+1)]
    F = reconstruct(counts)
    delta = [sum((-1)**j*comb(d+1,j)*counts[k-j] for j in range(k+1))
             for k in range(d+1)]
    print(name, "counts:", counts)
    print("h*:", delta, "F descending:", F.all_coeffs())
    seq = sturm(F)
    print("gcd degree:", seq[-1].degree(), "F(0):", F.eval(0))
    for t in [-S.oo, 0, S.Rational(13,3), S.oo]:
        vals = [(p.LC()*(-1)**p.degree() if t == -S.oo else
                 p.LC() if t == S.oo else p.eval(t)) for p in seq]
        signs = [int(S.sign(v)) for v in vals if v != 0]
        print(t, ''.join('+' if s > 0 else '-' for s in signs),
              'V =', sum(a != b for a,b in zip(signs, signs[1:])))
    if name == 'A':
        a, b, c = F.eval(5), F.diff().eval(5), F.diff().diff().eval(5)
        print("F,F',F'' at 5:", a,b,c, "Laguerre difference:", b*b-a*c)
```
