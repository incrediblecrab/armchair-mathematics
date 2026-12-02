```python
from collections import Counter
from itertools import product
from math import comb, factorial

import networkx as nx
import sympy as S

parent = nx.complete_graph(range(1, 13))
parent.remove_edges_from((v, v + 1) for v in range(1, 12, 2))
child = parent.copy()
child.remove_node(12)
s, y, z, u = S.symbols("s y z u")

def lattice_count(parts, m):
    # On sum(x)=0, polar potentials satisfy |p_i-p_j| <= 1 on each edge.
    # Normalize min(p)=0. Range <= 1 gives p.x <= sum(x_i^+).
    # If the range is 1+t > 1, the extremes form a missing pair (a,b),
    # and every other potential lies in [t,1]. Thus 0<t<=1 and
    # p=t*w+(1-t)*h, where w is 2 at a, 0 at b, 1 elsewhere, and
    # h lies in [0,1]^V (when t=1, p=w). Then w.x=x_a-x_b.
    # Conversely every cube potential and both orientations of w are feasible.
    # Hence mP requires exactly equal positive/negative mass <= m and
    # |x_a-x_b| <= m on each missing pair.
    dp = {(0, 0): 1}
    for part in parts:
        local = Counter()
        for vals in product(range(-m, m + 1), repeat=len(part)):
            if max(vals) - min(vals) > m:
                continue
            p = sum(v for v in vals if v > 0)
            n = -sum(v for v in vals if v < 0)
            if max(p, n) <= m:
                local[p, n] += 1
        nxt = Counter()
        for (p, n), a in dp.items():
            for (q, r), b in local.items():
                if p + q <= m and n + r <= m:
                    nxt[p + q, n + r] += a * b
        dp = nxt
    return sum(dp.get((v, v), 0) for v in range(m + 1))

def verify(G):
    complement = nx.complement(G)
    assert nx.is_connected(G) and max(dict(complement.degree()).values()) <= 1
    parts = list(nx.connected_components(complement))
    d = len(G) - 1
    counts = [lattice_count(parts, m) for m in range(d + 1)]
    print("type:", sorted(map(len, parts), reverse=True), "H(0..d):", counts)
    assert counts[1] == 1 + 2 * G.number_of_edges()

    row = counts
    H = S.Integer(0)
    for k in range(d + 1):
        H += S.Rational(row[0], factorial(k)) * S.prod(s - h for h in range(k))
        row = [b - a for a, b in zip(row, row[1:])]
    H = S.Poly(H, s, domain=S.QQ)
    assert H.degree() == d and all(H.eval(m) == a for m, a in enumerate(counts))

    delta = [sum((-1)**k * comb(d + 1, k) * counts[j-k] for k in range(j+1))
             for j in range(d+1)]
    print("delta:", delta)
    scale = 2**d * factorial(d)
    F = S.Poly(scale * S.I**(-d) * H.as_expr().subs(s, (S.I*z-1)/2),
               z, domain=S.ZZ)
    content, primitive = F.primitive()
    parity = d % 2
    assert all(e % 2 == parity for (e,), c in primitive.terms())
    Q = S.Poly(sum(c * u**((e-parity)//2) for (e,), c in primitive.terms()),
               u, domain=S.QQ)
    print("scaled transform = content*z^parity*Q(z^2):", content, parity, Q.as_expr())
    chain = [Q, Q.diff()]
    while True:
        rem = -chain[-2].rem(chain[-1])
        if rem.is_zero:
            break
        chain.append(rem)
    at_zero = [int(S.sign(p.eval(0))) for p in chain]
    at_inf = [int(S.sign(p.LC())) for p in chain]
    def variations(signs):
        v = [k for k in signs if k]
        return sum(a != b for a, b in zip(v, v[1:]))
    print("Sturm degrees, signs at 0 and +inf:",
          [p.degree() for p in chain], at_zero, at_inf)
    if chain[-1].degree() == 0 and Q.eval(0) != 0:
        on_R = parity + 2*(variations(at_zero) - variations(at_inf))
        print("roots on R, off R:", on_R, d-on_R)
    return F.as_expr().subs(z, 2*y) / scale

f, g = verify(parent), verify(child)
a = S.Rational(3, 4)
print("Wronskian at 3/4:", (f.diff(y)*g - f*g.diff(y)).subs(y, a))
```
