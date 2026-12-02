```python
from itertools import product
from fractions import Fraction
from math import comb
import numpy as np

# Vertex numbers are their binary labels. Parameter order: rungs 01,10,11,
# then diagonals on faces 0,1. The rung 00 is fixed at zero.
edges = [(h+a, h+b) for h in (0, 4)
         for a, b in ((0, 1), (1, 3), (3, 2), (2, 0))]
edges += [(i, i+4) for i in range(4)] + [(0, 3), (4, 7)]
n = len(edges)
N = 1 << n
bits = [1 << i for i in range(n)]
def gains(p):
    return [0, 0, 0, 1]*2 + [0] + list(p)

# Graphic rank, including isolated vertices in the component count.
cc = np.zeros((N, 8), dtype=np.int8)
cc[0] = np.arange(8)
graphic = np.zeros(N, dtype=np.int8)
for k, (u, v) in zip(bits, edges):
    old = cc[:k]
    a, b = old[:, u], old[:, v]
    cc[k:2*k] = np.where(old == a[:, None], b[:, None], old)
    graphic[k:2*k] = graphic[:k] + (a != b)

# Signed incidence vectors of all simple cycles, once per unoriented cycle.
adj = [[] for _ in range(8)]
for e, (u, v) in enumerate(edges):
    adj[u].append((v, e, 1))
    adj[v].append((u, e, -1))
cycles, masks = [], []
def walk(s, path, steps):
    for v, e, sign in adj[path[-1]]:
        if v == s and len(path) >= 3 and path[1] < path[-1]:
            row = [0]*n
            for j, t in steps + [(e, sign)]:
                row[j] = t
            cycles.append(row)
            masks.append(sum(bits[j] for j in range(n) if row[j]))
        elif v > s and v not in path:
            walk(s, path + [v], steps + [(e, sign)])
for s in range(8):
    walk(s, [s], [])
assert len(masks) == len(set(masks))
cycles = np.array(cycles, dtype=np.int16)
masks = np.array(masks, dtype=np.int32)

def cycle_ranks(p):
    unbalanced = np.zeros(N, dtype=bool)
    unbalanced[masks[(cycles @ gains(p)) % 3 != 0]] = True
    for bit in bits:
        v = unbalanced.reshape(-1, 2, bit)
        v[:, 1] |= v[:, 0]
    return graphic + unbalanced

def matrix_ranks(p):
    cols = []
    for (u, v), g in zip(edges, gains(p)):
        row = [0]*9
        row[u], row[v], row[8] = 2, 1, g
        cols.append(tuple(row))
    ranks = np.empty(N, dtype=np.int8)
    def visit(i, mask, basis):
        ranks[mask] = len(basis)
        for j in range(i, n):
            v = cols[j]
            for k, row in basis:
                f = v[k]
                if f:
                    v = tuple((a-f*b) % 3 for a, b in zip(v, row))
            k = next((k for k, a in enumerate(v) if a), None)
            new = basis if k is None else basis + ((k, tuple(a*v[k] % 3 for a in v)),)
            visit(j+1, mask | bits[j], new)
    visit(0, 0, ())
    return ranks

subset_sign = np.array([(-1)**m.bit_count() for m in range(N)], dtype=np.int64)
def compute(rank):
    assert rank[-1] == 8 and rank[255] == 7
    flat = np.ones(N, dtype=bool)
    for bit in bits:
        v = rank.reshape(-1, 2, bit)
        flat.reshape(-1, 2, bit)[:, 0] &= v[:, 0] < v[:, 1]
    layers = [np.flatnonzero(flat & (rank == i)) for i in range(9)]
    assert layers[0].tolist() == [0] and layers[8].tolist() == [N-1]

    # In the definition-level recurrence, combining (-x)^s and the top-flat
    # term leaves (-1)^(s+1) (1+x+...+x^(s-1)), s=8-i.
    h = [np.full((len(layers[i]), 8-i), (-1)**(9-i), dtype=np.int64)
         for i in range(8)]
    for j in range(7, 0, -1):
        w = 8-j
        z = np.zeros((N, w), dtype=np.int64)
        z[layers[j]] = h[j]
        bound = len(layers[j])*int(np.abs(h[j]).max())
        assert bound < 2**62
        for bit in bits:
            v = z.reshape(-1, 2, bit, w)
            v[:, 0] += v[:, 1]
        for i in range(j):
            d = j-i
            assert int(np.abs(h[i]).max()) + (d+1)*bound < 2**62
            term = (-1)**(d+1) * z[layers[i]]
            for k in range(d+1):
                h[i][:, k:k+w] += term

    H = tuple(map(int, h[0][0]))
    assert H == H[::-1]
    assert H[0] == int(subset_sign[rank == 8].sum())  # top Möbius invariant
    G = []
    for k in range(4):
        G.append(H[k] - sum(g*comb(7-2*j, k-j) for j, g in enumerate(G)))
    assert H == tuple(sum(g*comb(7-2*j, k-j) for j, g in enumerate(G)
                          if 0 <= k-j <= 7-2*j) for k in range(8))
    return tuple(G), H, tuple(map(len, layers))

def disc(G):
    a, b, c, d = G
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

binary = list(product(range(2), repeat=5))
ternary = list(product(range(3), repeat=5))
results = {}
for group in (binary, [p for p in ternary if 2 in p]):
    for p in group:
        results[p] = compute(cycle_ranks(p))

for name, grid in (("binary", binary), ("full ternary", ternary)):
    Gs = [results[p][0] for p in grid]
    Ds = list(map(disc, Gs))
    print(name, "assignments", len(grid), "distinct G", len(set(Gs)),
          "coefficient ranges", [(min(c), max(c)) for c in zip(*Gs)])
    print("discriminant range", (min(Ds), max(Ds)),
          "counts (<0,=0,>0)", (sum(d<0 for d in Ds), Ds.count(0), sum(d>0 for d in Ds)))

lo = min(ternary, key=lambda p: disc(results[p][0]))
def normalized(p):
    a, b, c, d = results[p][0]
    return Fraction(disc((a,b,c,d)), (b*c)**2) if b*c else Fraction(0)
near = min(ternary, key=normalized)
exceptional = [p for p in ternary if disc(results[p][0]) <= 0 or min(results[p][0]) <= 0]
for p in dict.fromkeys([(0,)*5, lo, near] + exceptional[:1]):
    R = matrix_ranks(p)
    assert np.array_equal(R, cycle_ranks(p))
    G, H, layers = compute(R)
    assert (G,H,layers) == results[p]
    print("matrix-verified", p, "flats by rank", layers, "G", G, "H*", H,
          "disc", disc(G), "disc/(g1*g2)^2", normalized(p))
print("minimum raw discriminant tuple", lo, "minimum normalized tuple", near)

if exceptional:
    import sympy as sp
    x = sp.symbols("x")
    for p in exceptional:
        H = results[p][1]
        P = sp.Poly(sum(c*x**i for i,c in enumerate(H)), x).sqf_part()
        count = P.count_roots(-sp.oo, 0)
        if count < P.degree():
            R = matrix_ranks(p)
            assert np.array_equal(R, cycle_ranks(p)) and compute(R) == results[p]
            print("COUNTEREXAMPLE", p, "G,H*,flats", results[p],
                  "square-free degree", P.degree(), "nonpositive root count", count,
                  "all-real root count", P.count_roots(-sp.oo, sp.oo))
            break
else:
    # Search for a short sign certificate shared by all assignments.
    Gs = set(r[0] for r in results.values())
    probes = sorted({Fraction(a,b) for a in range(1,13) for b in range(1,65)},
                    key=lambda z: (z.numerator+z.denominator, z.denominator))
    neg, pos = [], []
    for z in probes:
        p, q = z.numerator, z.denominator
        vals = [a*q**3-b*p*q*q+c*p*p*q-d*p**3 for a,b,c,d in Gs]
        if max(vals) < 0:
            neg.append((z,min(vals),max(vals)))
        if min(vals) > 0:
            pos.append((z,min(vals),max(vals)))
    pair = next(((s,t) for t in pos for s in neg if s[0] < t[0]), None)
    print("shared separators (magnitude, min and max of q^3 G(-p/q)):", pair)
```
