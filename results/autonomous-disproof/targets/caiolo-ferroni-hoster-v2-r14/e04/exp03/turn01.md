```python
from itertools import combinations, groupby
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

def triples(s):
    return {tuple(map(int, t)) for t in s.split()}

T = triples("123 124 135 146 156 236 245 256 345 346")
C = triples("123 124 345 346")
T2 = {tuple(sorted({1: 2, 2: 1}.get(i, i) for i in t)) for t in T}
edges = {e: k for k, e in enumerate(combinations(range(1, 8), 2))}

def boundary(t):
    i, j, k = t
    v = np.zeros(21, dtype=np.int16)
    v[edges[i, j]], v[edges[i, k]], v[edges[j, k]] = 1, -1, 1
    return v

def insert(v, piv, p):
    for i, b in enumerate(piv):
        a = int(v[i])
        if not a:
            continue
        if b is None:
            piv[i] = v if a == 1 else (pow(a, -1, p) * v) % p
            return i
        v = (v - a*b) % p
    return None

def rank_table(p, D):
    E = sorted(((T | T2) - C) | {(i, j, 7) for i, j in combinations(D, 2)})
    assert len(E) == 16
    piv = [None]*21
    for t in sorted(C):
        assert insert(boundary(t) % p, piv, p) is not None
    cols = np.array([boundary(t) for t in E]) % p
    for i, b in enumerate(piv):
        if b is not None:
            cols = (cols - cols[:, i:i+1]*b) % p
    cols = cols[:, [i for i, b in enumerate(piv) if b is None]]
    piv = [None]*cols.shape[1]
    rank = np.empty(1 << len(E), dtype=np.int8)

    def visit(start, mask, r):
        rank[mask] = r
        for i in range(start, len(E)):
            k = insert(cols[i], piv, p)
            visit(i+1, mask | (1 << i), r + (k is not None))
            if k is not None:
                piv[k] = None
    visit(0, 0, 0)
    for plane in (T, T2):
        bits = [1 << E.index(t) for t in plane - C]
        m = sum(bits)
        assert len(bits) == 6 and rank[m] == (5 if p == 2 else 6)
        assert all(rank[m ^ b] == 5 for b in bits)
    return rank

def gamma(rank):
    n = (len(rank)-1).bit_length()
    masks = np.arange(len(rank), dtype=np.int32)
    closure = masks.copy()
    for i in range(n):
        b = 1 << i
        closure |= np.where(rank[masks | b] == rank, b, 0)
    flats = np.flatnonzero(masks == closure)
    top, r = len(rank)-1, int(rank[-1])
    assert closure[0] == 0
    # State: last minimum-new-element label, number of ascents, last was ascent.
    # A sentinel above all labels makes the first cover cost no ascent.
    dp = {0: {(1 << n, 0, False): 1}}
    for k in range(r):
        nxt = {}
        for F, states in dp.items():
            assert rank[F] == k
            unseen = top ^ F
            while unseen:
                b = unseen & -unseen
                G = int(closure[F | b])
                assert rank[G] == k+1
                unseen &= ~G
                dest = nxt.setdefault(G, {})
                for (prev, j, was), count in states.items():
                    asc = b > prev
                    if asc and (was or k+1 == r):
                        continue
                    key = (b, j + asc, asc)
                    dest[key] = dest.get(key, 0) + count
        dp = nxt
    g = [0]*((r-1)//2+1)
    for (_, j, _), v in dp[top].items():
        g[j] += v
    # Independent constant-term check: crosscut sum for mu(bottom,top).
    mu = sum((-1)**m.bit_count() for m in np.flatnonzero(rank == r).tolist())
    assert g[0] == (-1)**r * mu
    return r, len(flats), tuple(g)

z = sp.Symbol("z")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (Q.degree(),
            variations([(-1)**h.degree()*h.LC() for h in seq]),
            variations([h.eval(0) for h in seq]))

pairs = ({1, 2}, {3, 4}, {5, 6})
orbits = {}
for D in combinations(range(1, 7), 4):
    sig = tuple(len(set(D) & pair) for pair in pairs)
    orbits.setdefault(sig, []).append(D)

results = []
for sig, Ds in sorted(orbits.items()):
    D = Ds[0]
    ranks = {}
    for p in (2, 3):
        ranks[p] = rank_table(p, D)
        r, nf, g = gamma(ranks[p])
        d, vminus, vzero = sturm(g)
        results.append(g)
        print("D", D, "signature", sig, "orbit", len(Ds), "p", p,
              "rank", r, "flats", nf, "gamma", g,
              "(degQ,V(-inf),V(0))", (d, vminus, vzero),
              "DEFICIT" if vminus-vzero < d else "PASS", flush=True)
    changed = ranks[2] != ranks[3]
    print("changed subset ranks (r2,r3):",
          dict(sorted(Counter(zip(ranks[2][changed].tolist(),
                                  ranks[3][changed].tolist())).items())), flush=True)

def scaled(g, t):
    a, b = -t.numerator, t.denominator
    return sum(c*a**j*b**(len(g)-1-j) for j, c in enumerate(g))

grid = sorted({Fraction(a, b) for a in range(1, 65) for b in range(1, 65)})
common = []
for t in grid:
    values = [scaled(g, t) for g in results]
    if min(values) > 0 or max(values) < 0:
        common.append((1 if min(values) > 0 else -1, t))
print("common sign runs at z=-t, increasing t (one simplest witness per run):")
for sign, run in groupby(common, key=lambda a: a[0]):
    t = min((a[1] for a in run), key=lambda t: (t.numerator+t.denominator, t))
    print("t", t, "sign", sign, "minimum absolute scaled evaluation",
          min(abs(scaled(g, t)) for g in results))
```
