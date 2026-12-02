```python
from itertools import product, combinations_with_replacement
from math import comb, prod
import sympy as sp

z = sp.Symbol("z")
points = tuple(range(1, 8))  # e1=1, e2=2, e3=4; binary addition is XOR
rank = []
for mask in range(128):
    span = {0}
    for i, p in enumerate(points):
        if mask >> i & 1:
            span |= {v ^ p for v in span}
    rank.append(len(span).bit_length() - 1)

def flat_table(cap):
    # k[c] is the dual corank of the flat with complement counts c.
    k, H = {}, {}
    choose = [[comb(i, j) for j in range(i + 1)] for i in range(5)]
    for c in product(*(range(v + 1) for v in cap)):
        s = sum(1 << i for i, v in enumerate(c) if v)
        if any(v == 1 and rank[s ^ (1 << i)] != rank[s]
               for i, v in enumerate(c)):
            continue
        r = sum(c) - rank[s]
        if not any(c):
            k[c], H[c] = 0, (1,)
            continue
        assert r > 0
        diff = [0] * (r + 2)
        for d in product(*(range(v + 1) for v in c)):
            if d not in H:
                continue
            j = r - k[d]
            assert j > 0
            m = prod(choose[u][v] for u, v in zip(c, d))
            w = m if j % 2 else -m
            # Subtract m Q_j H[d], Q_j=(-1)^j(1+...+x^j).
            for i, h in enumerate(H[d]):
                diff[i] += w * h
                diff[i + j + 1] -= w * h
        h, value = [], 0
        for i in range(r + 1):
            value += diff[i]
            h.append(value + ((-1)**r if i == r else 0))
        assert h.pop() == 0 and h == h[::-1]
        k[c], H[c] = r, tuple(h)
    return k, H

def gamma(h):
    residual = list(h)
    n = len(h) - 1
    g = []
    for i in range(n // 2 + 1):
        a = residual[i]
        g.append(a)
        for j in range(n - 2*i + 1):
            residual[i+j] -= a * comb(n - 2*i, j)
    assert not any(residual)
    return tuple(g)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_negative(P):
    S = P.sqf_part().sturm()
    vminus = variations([sp.sign(p.LC()) * (-1)**p.degree() for p in S])
    vzero = variations([sp.sign(p.eval(0)) for p in S])
    return vminus, vzero

profiles = [t for t in combinations_with_replacement(range(2, 5), 3)
            if sum(t) >= 8]
by_rank = {}
paired = {}
scale = 10**9
for placement, heavy in (("line", (1, 2, 3)), ("basis", (1, 2, 4))):
    cap = tuple(4 if p in heavy else 1 for p in points)
    K, H = flat_table(cap)
    for t in profiles:
        sizes = dict(zip(heavy, t))
        c = tuple(sizes.get(p, 1) for p in points)
        r, g = K[c], gamma(H[c])
        assert r == sum(t) + 1
        # The smallest dependent dual set is the complement of a
        # maximum-weight primal hyperplane.
        girth = min(sum(v for p, v in zip(points, c)
                        if (p & w).bit_count() % 2) for w in points)
        assert girth == (4 if placement == "line" else t[0] + 3)
        # Independent check: dual spanning sets complement primal independent sets.
        independent_sum = sum((-1)**rank[s] * prod(c[i] for i in range(7)
                              if s >> i & 1) for s in range(128)
                              if s.bit_count() == rank[s])
        assert g[0] == -independent_sum
        P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
        sfdeg = P.sqf_part().degree()
        V = sturm_negative(P)
        print(placement, t, "rank", r, "girth", girth, "gamma", g,
              "sqfdeg", sfdeg, "V(-inf),V(0)", V)
        if V[0] - V[1] != sfdeg:
            print("DEFICIT", placement, t, g, sfdeg - (V[0] - V[1]), flush=True)
            continue
        I = [ab for ab, mult in P.intervals(eps=sp.Rational(1, 10**20))]
        assert len(I) == sfdeg and all(b < 0 for a, b in I)
        by_rank.setdefault(r, []).append((P, I))
        # For roots u<v<0 take relative gap (v-u)/|u| = 1-v/u.
        bounds = [(1 - b0/a1, 1 - b1/a0)
                  for (a0, a1), (b0, b1) in zip(I, I[1:])]
        lo, hi = min(a for a, b in bounds), min(b for a, b in bounds)
        pairs = [i+1 for i, (a, b) in enumerate(bounds) if a <= hi]
        paired.setdefault(t, {})[placement] = (lo, hi)
        print("  closest pair, indexed from most negative:", pairs,
              "gap enclosure / 10^9:", (sp.floor(lo*scale), sp.ceiling(hi*scale)))

for t, d in paired.items():
    if len(d) == 2:
        l, b = d["line"], d["basis"]
        smaller = "line" if l[1] < b[0] else "basis" if b[1] < l[0] else "unresolved"
        print("smaller gap", t, smaller)

# Seek compact rational sign certificates shared by all cases at each rank.
for r, cases in sorted(by_rank.items()):
    m = cases[0][0].degree()
    if any(len(I) != m for P, I in cases):
        continue
    cuts = []
    for i in range(m-1):
        a = max(I[i][1] for P, I in cases)
        b = min(I[i+1][0] for P, I in cases)
        if a >= b:
            break
        for q in range(1, 10001):
            v = sp.Rational(sp.floor(a*q) + 1, q)
            if v < b:
                cuts.append(v)
                break
    if len(cuts) == m-1:
        for P, I in cases:
            signs = [sp.sign(P.LC()) * (-1)**m]
            signs += [sp.sign(P.eval(v)) for v in cuts + [0]]
            assert variations(signs) == m
        print("rank", r, "common cuts from -inf to 0:", cuts,
              "polynomials certified:", len(cases))
```
