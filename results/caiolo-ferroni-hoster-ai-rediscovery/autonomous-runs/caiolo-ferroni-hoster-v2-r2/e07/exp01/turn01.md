```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

t = sp.symbols("t")

@lru_cache(None)
def masks(n):
    I = np.arange(1 << n, dtype=np.int32)
    sizes = np.fromiter((i.bit_count() for i in range(1 << n)), np.int32)
    return I, sizes

def lattice(p, T):
    cols = [w for w in range(1, 8) if w != p] + [8, 9, 16, 18] + [24 ^ w for w in T]
    n = len(cols)
    I, sizes = masks(n)
    # The annihilator of the columns selected by S has 2^(5-r_N(S)) elements.
    perp = np.ones(len(I), dtype=np.int32)
    for a in range(1, 32):
        support = sum(1 << i for i, c in enumerate(cols) if (a & c).bit_count() % 2)
        perp += (I & support) == 0
    lut = np.full(33, -1, dtype=np.int32)
    for j in range(6):
        lut[1 << j] = 5 - j
    rn = lut[perp]
    assert rn.min() == 0 and rn[-1] == 5
    rm = sizes - 5 + rn[::-1]
    flat = np.ones(len(I), dtype=bool)
    for i in range(n):
        b = 1 << i
        flat &= ((I & b) != 0) | (rm[I | b] > rm)
    R = n - 5
    levels = [I[flat & (rm == k)] for k in range(R + 1)]
    assert levels[0].tolist() == [0] and levels[-1].tolist() == [len(I) - 1]
    rank_size = tuple(map(int, np.bincount(6 * sizes + rn, minlength=6*(n+1))))
    return n, levels, rank_size

def solve(n, levels):
    R = len(levels) - 1
    H = np.zeros((1 << n, R + 1), dtype=np.int64)
    for k, ids in enumerate(levels):
        H[ids, R-k] = (-1)**(R-k)  # A_{F,top}
    bounds = [1] * (R + 1)
    for j in range(R, 0, -1):
        ids = levels[j]
        width = max(1, R-j)
        assert not H[ids, width:].any()
        v = H[ids, :width]
        assert v.min() >= 0
        total_bound = len(ids) * int(v.max())
        assert total_bound < 2**63
        Z = np.zeros((1 << n, width), dtype=np.int64)
        Z[ids] = v
        # Superset zeta transform: each labeled upper flat contributes exactly once.
        for i in range(n):
            B = Z.reshape(-1, 2, 1 << i, width)
            B[:, 0] += B[:, 1]
        for k in range(j):
            g = j - k
            ids_k = levels[k]
            bounds[k] += min(width, g+1) * total_bound
            assert bounds[k] < 2**63
            v = H[ids_k].copy()
            term = Z[ids_k] if g % 2 else -Z[ids_k]
            for a in range(g+1):
                v[:, a:a+width] += term  # subtract C_g times upper-column sum
            H[ids_k] = v
    h = tuple(map(int, H[0, :R]))
    assert H[0, R] == 0 and h == h[::-1]
    rem = list(h)
    gamma = []
    for i in range((R-1)//2 + 1):
        c = rem[i]
        gamma.append(c)
        for a in range(R-2*i):
            rem[a+i] -= c * comb(R-1-2*i, a)
    assert not any(rem)
    return h, tuple(gamma)

def variations(s):
    s = [int(sp.sign(a)) for a in s if a != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

@lru_cache(None)
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    return (P.degree(), Q.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.eval(0) for f in seq]))

def scaled(g, z):
    a, b = z.numerator, z.denominator
    d = len(g)-1
    return sum(c*a**i*b**(d-i) for i, c in enumerate(g))

def separators(gs):
    d = len(gs[0])-1
    for refinement in (1, 2, 4, 8, 16):
        grid = sorted({Fraction(2)**e * Fraction(j, refinement)
                       for e in range(-20, 21) for j in range(refinement, 2*refinement)})
        found = []
        for u in grid:
            vals = [scaled(g, -u) for g in gs]
            sign = (-1)**(len(found)+1)
            if all(sign*v > 0 for v in vals):
                found.append((str(-u), min(vals), max(vals)))
                if len(found) == d-1:
                    return found
    return None

rows = []
for k in (3, 4):
    reps = []
    for T in combinations(range(8), k):
        orbit = {tuple(sorted(w ^ a for w in T)) for a in range(4)}
        if T == min(orbit):
            reps.append((T, len(orbit)))
    assert len(reps) == {3:14, 4:22}[k]
    assert sum(o for _, o in reps) == comb(8, k)
    for p in (1, 3, 4):
        for T, mult in reps:
            n, levels, rs = lattice(p, T)
            h, g = solve(n, levels)
            cert = sturm(g)
            rows.append(dict(p=p, T=T, k=k, m=sum(w<4 for w in T), mult=mult,
                             h=h, g=g, cert=cert, rs=rs, flats=sum(map(len, levels))))
        print("finished |T|,p:", k, p, flush=True)

for k in (3, 4):
    rr = [a for a in rows if a["k"] == k]
    gs = sorted({a["g"] for a in rr})
    print("\n|T| =", k, "representatives/presentations/distinct G:",
          len(rr), sum(a["mult"] for a in rr), len(gs))
    print("Sturm (deg G,deg Q,V(-inf),V(0)) by representative:",
          dict(Counter(a["cert"] for a in rr)))
    print("constant/leading coefficient ranges:",
          [(min(g[i] for g in gs), max(g[i] for g in gs)) for i in (0,-1)])
    print("common separators (a/b, min b^d G, max b^d G):", separators(gs))
    for p in (1, 3, 4):
        print("p =", p, "(mixed lines, representatives, distinct G):",
              [(m, len(group), len({a["g"] for a in group}))
               for m in range(k+1)
               if (group := [a for a in rr if a["p"] == p and a["m"] == m])])
    pairs = [(a,b) for a,b in combinations(rr,2)
             if (a["p"],a["m"]) == (b["p"],b["m"]) and a["g"] != b["g"]]
    if pairs:
        a,b = max(pairs, key=lambda ab: (ab[0]["rs"] == ab[1]["rs"],
                                          ab[0]["rs"][6*3+2] == ab[1]["rs"][6*3+2],
                                          -sum(x != y for x,y in zip(ab[0]["rs"], ab[1]["rs"]))))
        print("placement comparison; identical subset-rank histogram:", a["rs"] == b["rs"])
        for z in (a,b):
            print(" p,T,mixed,total 3-point lines,#dual flats,G,H*:",
                  z["p"], z["T"], z["m"], z["rs"][6*3+2], z["flats"], z["g"], z["h"])
for a in rows:
    d, qd, vi, vz = a["cert"]
    if vi-vz != qd or a["g"][0] == 0:
        print("CANDIDATE for independent inversion:", {k:a[k] for k in ("p","T","g","h","cert")})
```
