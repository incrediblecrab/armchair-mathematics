```python
from itertools import combinations, permutations
from math import comb, factorial
from fractions import Fraction
import networkx as nx
import numpy as np
import sympy as sp

def attach(edges, marked):
    edges = sorted(tuple(sorted(e)) for e in edges)
    tree = nx.Graph()
    tree.add_nodes_from(v for e in edges for v in e)
    chords = []
    for a, b in edges:
        if nx.has_path(tree, a, b):
            chords.append((a, b))
        else:
            tree.add_edge(a, b)
    assert nx.is_tree(tree)
    col = dict.fromkeys(edges, 0)
    for i, (a, b) in enumerate(chords):
        path = nx.shortest_path(tree, a, b)
        for e in [(a, b)] + list(zip(path, path[1:])):
            col[tuple(sorted(e))] |= 1 << i
    out = {e: col[e] for e in edges if not set(e).intersection(marked)}
    for i, v in enumerate(marked):
        line = [col[e] for e in edges if v in e]
        assert len(set(line)) == len(line) == 3 and 0 not in line
        assert line[0] ^ line[1] ^ line[2] == 0
        z = 1 << (len(chords) + i)
        for j, u in enumerate([0] + line):
            out["z", v, j] = z ^ u
    return out

def stretch(cols, keys, m):
    out = cols.copy()
    dim = max(out.values()).bit_length()
    for key in keys:
        for i in range(1, m):
            bit = 1 << dim
            dim += 1
            out[key] ^= bit
            out["series", key, i] = bit
    return out

def subset_zeta(a, n):
    # Each row is indexed by ground-set masks.
    for i in range(n):
        b = a.reshape(a.shape[0], -1, 2, 1 << i)
        b[:, :, 1, :] += b[:, :, 0, :]

def lattice(columns):
    n = len(columns)
    N = 1 << n
    pivots, deps = {}, []
    for i, v in enumerate(columns):
        tag = 1 << i
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v, tag
                break
            u, w = pivots[p]
            v, tag = v ^ u, tag ^ w
        if not v:
            deps.append(tag)
    code = [0]
    for v in deps:
        code += [u ^ v for u in code]
    cnt = np.zeros((1, N), dtype=np.int32)
    cnt[0, code] = 1
    subset_zeta(cnt, n)
    cnt = cnt[0]
    assert np.all((cnt & (cnt - 1)) == 0) and cnt.min() == 1
    pop = np.zeros(N, dtype=np.int8)
    for i in range(n):
        s = 1 << i
        pop[s:2*s] = pop[:s] + 1
    logs = np.array([i.bit_length() - 1 for i in range(len(code) + 1)], dtype=np.int8)
    rk = pop - logs[cnt]
    r = len(pivots)
    assert rk[-1] == r
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        a = rk.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:, 0, :] &= a[:, 0, :] < a[:, 1, :]
    layers = [np.flatnonzero(flat & (rk == k)) for k in range(r + 1)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [N - 1]
    spanning = pop[rk == r]
    mu = len(spanning) - 2 * int(np.count_nonzero(spanning & 1))
    return layers, mu

def dual_chow(n, layers):
    # Z_x[U,V]=(-x)^d, Z_1[U,V]=(-1)^d. The twisted kernel is Z_x^{-1} Z_1.
    # Thus H*=A^{-1} Z_x, A=(x Z_x-Z_1)/(x-1), A[U,V]=(-1)^d [d+1]_x.
    r = len(layers) - 1
    # By Thm 4.9 for F*=A^{-1}, each maximal chain contributes at most 2^k
    # at x=1; a chain ending at rank k is determined by its k distinct labels.
    # This bounds even the absolute partial sums before signs cancel.
    bound = sum((r-k+1) * 2**k * factorial(n)//factorial(n-k) for k in range(r+1))
    assert bound < 2**63
    f = [np.zeros((k+1, len(L)), dtype=np.int64) for k, L in enumerate(layers)]
    f[0][0, 0] = 1
    h = np.zeros(r+1, dtype=np.int64)
    for k in range(r):
        assert np.array_equal(f[k], f[k][::-1]) and f[k].min() >= 0
        z = np.zeros((k//2+1, 1 << n), dtype=np.int64)
        z[:, layers[k]] = f[k][:k//2+1]
        subset_zeta(z, n)
        mirror = np.minimum(np.arange(k+1), np.arange(k, -1, -1))
        for j in range(k+1, r+1):
            d = j-k
            sums = z[:, layers[j]][mirror]
            if j == r:
                h[d:d+k+1] += (-1)**d * sums[:, 0]
            term = sums if d % 2 else -sums
            for shift in range(d+1):
                f[j][shift:shift+k+1] += term
        del z
    h += f[r][:, 0]
    assert h[-1] == 0 and np.array_equal(h[:-1], h[-2::-1])
    return list(map(int, h[:-1]))

t = sp.Symbol("t")
results = {}
def test(name, cols, expected_n, expected_r):
    columns = list(cols.values())
    assert len(columns) == expected_n
    layers, mu = lattice(columns)
    r = len(layers) - 1
    assert r == expected_r
    h = dual_chow(len(columns), layers)
    assert h[0] == (-1)**r * mu
    rem, gamma = h.copy(), []
    for i in range((r-1)//2+1):
        a = rem[i]
        gamma.append(a)
        for j in range(r-2*i):
            rem[i+j] -= a * comb(r-1-2*i, j)
    assert not any(rem)
    g = sp.Poly.from_list(gamma[::-1], t, domain=sp.QQ)
    sf = g.sqf_part()
    chain = sf.sturm()
    def variations(signs):
        v = [int(sp.sign(x)) for x in signs if x != 0]
        return sum(a != b for a, b in zip(v, v[1:]))
    left = variations([p.LC() * (-1)**p.degree() for p in chain])
    right = variations([p.eval(0) for p in chain])
    good = left-right == sf.degree() and g.eval(0) != 0
    print(name, "n,r =", (len(columns), r), "flats =", sum(map(len, layers)),
          "G ascending =", gamma, "sqf degree =", sf.degree(),
          "Sturm(-inf,0) =", (left, right), "all negative =", good, flush=True)
    if name == "K3,5" or not good:
        print("binary columns =", columns, "flats by rank =", list(map(len, layers)),
              "H* ascending =", h, flush=True)
    results[name] = (r, gamma)
    if not good:
        raise SystemExit("Inspect the exact polynomial and columns above.")

k35 = [(a, b) for a in range(3) for b in range(3, 8)]
test("K3,5", attach(k35, (3, 4, 5)), 18, 11)

cube = [(v, v ^ b) for v in range(8) for b in (1, 2, 4) if v < (v ^ b)]
autos = []
for p in permutations(range(3)):
    for shift in range(8):
        autos.append(tuple(shift ^ sum(((v >> i) & 1) << p[i] for i in range(3))
                           for v in range(8)))
unseen = set(combinations(range(8), 4))
while unseen:
    mark = min(unseen)
    orbit = {tuple(sorted(a[v] for v in mark)) for a in autos}
    assert orbit <= unseen
    unseen -= orbit
    internal = sum(a in mark and b in mark for a, b in cube)
    name = f"cube {mark} orbit={len(orbit)} internal={internal}"
    test(name, attach(cube, mark), 16 + internal, 9)

k44minus = [(a, b) for a in range(4) for b in range(4, 8) if (a, b) != (0, 7)]
base = attach(k44minus, (0,))
for m in (1, 2, 3):
    cols = stretch(base, [("z", 0, 0), (1, 4)], m)
    test(f"series m={m}", cols, 16+2*(m-1), 9+2*(m-1))

def sign_at_minus(g, a):
    p, q = -a.numerator, a.denominator
    d = len(g)-1
    v = sum(c*p**i*q**(d-i) for i, c in enumerate(g))
    return (v > 0) - (v < 0)

grid = sorted({Fraction(p, q) for p in range(1, 81) for q in range(1, 81)})
for r in sorted({r for r, _ in results.values()}):
    gs = [g for rr, g in results.values() if rr == r]
    d = len(gs[0])-1
    start, separators = 0, []
    for j in range(1, d):
        target = (-1)**j
        def match(i):
            return all(sign_at_minus(g, grid[i]) == target for g in gs)
        while start < len(grid) and not match(start):
            start += 1
        end = start
        while end < len(grid) and match(end):
            end += 1
        if start == end:
            break
        a = min(grid[start:end], key=lambda v: (v.numerator+v.denominator, v))
        separators.append(str(-a))
        start = end
    print("rank", r, "cases", len(gs), "common separators from 0 toward -infinity:",
          separators, "complete =", len(separators) == d-1, flush=True)
```
