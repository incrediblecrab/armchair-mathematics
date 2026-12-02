```python
from itertools import combinations
from functools import cache
from math import comb
import networkx as nx
import sympy as sp

# Deleting one vertex of a cubic graph leaves exactly three degree-2
# vertices. Joining a new vertex to those three recovers the graph.
reps = [nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4)),
        nx.cubical_graph()]
for a in nx.graph_atlas_g():
    if len(a) == 7 and sorted(dict(a.degree()).values()) == [2]*3 + [3]*4:
        c = a.copy()
        c.add_edges_from((7, v) for v, d in a.degree() if d == 2)
        if not any(nx.is_isomorphic(c, h) for h in reps):
            reps.append(c)
assert len(reps) == 6

pairs = list(combinations(range(8), 2))
N = 1 << 16
E = N - 1
B = 1 << 64
x = sp.Symbol("x")

def bits(s):
    while s:
        b = s & -s
        yield b
        s -= b

def lattice(edges):
    part = [tuple(range(8))] * N
    rank = bytearray(N)
    for kept in range(N):
        if kept:
            b = kept & -kept
            p = part[kept-b]
            i, j = edges[b.bit_length()-1]
            u, v = p[i], p[j]
            part[kept] = p if u == v else tuple(u if a == v else a for a in p)
        f = E ^ kept
        rank[f] = f.bit_count() + 1 - len(set(part[kept]))
    assert rank[0] == 0 and rank[E] == 9
    cl = [0]*N
    layers = [[] for _ in range(10)]
    for f in range(N):
        cl[f] = f | sum(b for b in bits(E ^ f) if rank[f | b] == rank[f])
        if cl[f] == f:
            layers[rank[f]].append(f)
    return rank, cl, layers

def gamma(cl, layers):
    covers = {}
    for layer in layers:
        for f in layer:
            upper = {cl[f | b] for b in bits(E ^ f)}
            covers[f] = [(h, (h ^ f) & -(h ^ f)) for h in upper]

    @cache
    def paths(f, last, prev_ascent):
        if f == E:
            return 1
        val = 0
        for h, lab in covers[f]:
            asc = lab > last
            if not (asc and (prev_ascent or h == E)):
                val += paths(h, lab, asc) << (64*asc)
        return val
    val = paths(0, N, False)
    paths.cache_clear()
    # Each chain is determined by its nine labels, so each count < B.
    assert val < B**5
    return [(val >> (64*j)) % B for j in range(5)]

def kernel_H(layers):
    # R=(zeta^rev)^sgn, Z=zeta^sgn; the kernel is R^-1 Z.
    # Definition 2.4 gives T H* = R with T=(xR-Z)/(x-1).
    # Evaluate this triangular system's top column at x=B.
    h = {f: (-B)**(9-k) for k, layer in enumerate(layers) for f in layer}
    T = [(-1)**d * ((B**(d+1)-1)//(B-1)) for d in range(10)]
    for j in range(9, 0, -1):
        sums = [0]*N
        for t in layers[j]:
            v = h[t]
            s = t
            while s:
                s = (s-1) & t
                sums[s] += v
        for k in range(j):
            for f in layers[k]:
                h[f] -= T[j-k]*sums[f]
    # In T^-1 R each strict-chain term has coefficient 1-norm <= 2^9,
    # since d+1 <= 2^d. There are <= 16^9 * 2^9 such chains, by
    # refining to a maximal chain. Thus balanced base-B decoding is exact.
    val = h[0]
    out = []
    for _ in range(9):
        a = (val+B//2) % B - B//2
        out.append(a)
        val = (val-a)//B
    assert val == 0
    return out

def sturm(coeff):
    p = sp.Poly.from_list(coeff[::-1], x, domain=sp.QQ)
    while p.TC() == 0:
        p = p.exquo(sp.Poly(x, x, domain=sp.QQ))
    q = p.exquo(p.gcd(p.diff())).monic()
    s = q.sturm()
    def variations(vals):
        signs = [v > 0 for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (q.degree(), variations([a.LC()*(-1)**a.degree() for a in s]),
            variations([a.TC() for a in s]))

for i, cubic in enumerate(reps):
    edges = [e for e in pairs if not cubic.has_edge(*e)]
    rank, cl, layers = lattice(edges)
    g = gamma(cl, layers)
    h = kernel_H(layers)
    assert h == [sum(a*comb(8-2*j, k-j) for j, a in enumerate(g)
                     if 0 <= k-j <= 8-2*j) for k in range(9)]
    bonds4 = sum(1 for f in range(N) if f.bit_count() == 4 and rank[f] == 3
                 and all(rank[f-b] == 3 for b in bits(f)))
    ident = hex(sum(1 << j for j, e in enumerate(pairs) if cubic.has_edge(*e)))
    print("case", i+1, "cubic mask (lex pairs, 01 is bit 0)", ident,
          "4-bonds", bonds4, "flats", sum(map(len, layers)),
          "gamma ascending", g, "kernel H* ascending", h,
          "Sturm (squarefree degree,V(-inf),V(0)): gamma", sturm(g),
          "H*", sturm(h), flush=True)
```
