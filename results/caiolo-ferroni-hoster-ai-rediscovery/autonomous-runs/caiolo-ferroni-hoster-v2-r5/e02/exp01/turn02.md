```python
from itertools import combinations
from functools import cache
import networkx as nx
import numpy as np
import sympy as sp

pairs = list(combinations(range(8), 2))
N = 1 << 16
ALL = N - 1
x = sp.Symbol("x")

def cubic(i, need, edges):
    if i == 8:
        yield nx.Graph(edges)
        return
    for ns in combinations([j for j in range(i+1, 8) if need[j]], need[i]):
        d = need.copy()
        d[i] = 0
        for j in ns:
            d[j] -= 1
        if all(d[j] <= 6-i for j in range(i+1, 8)):
            yield from cubic(i+1, d, edges + [(i, j) for j in ns])

reps = [nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4)),
        nx.cubical_graph()]
freq = [0, 0]
for g in cubic(1, [0,2,2,2,3,3,3,3], [(0,1),(0,2),(0,3)]):
    for i, h in enumerate(reps):
        if nx.is_isomorphic(g, h):
            freq[i] += 1
            break
    else:
        reps.append(g)
        freq.append(1)
assert len(reps) == 6 and all(freq)
print("Cubic class sizes with neighborhood of 0 fixed:", freq, flush=True)

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def lattice(edges):
    rank = bytearray(N)
    for kept in range(N):
        parts = [1 << i for i in range(8)]
        c = 8
        for b in bits(kept):
            i, j = edges[b.bit_length()-1]
            if parts[i] != parts[j]:
                union = parts[i] | parts[j]
                for v in bits(union):
                    parts[v.bit_length()-1] = union
                c -= 1
        f = ALL ^ kept
        rank[f] = f.bit_count() + 1 - c
    assert rank[0] == 0 and rank[ALL] == 9
    cl = [0]*N
    layers = [[] for _ in range(10)]
    for f in range(N):
        cl[f] = f | sum(b for b in bits(ALL ^ f) if rank[f | b] == rank[f])
        if cl[f] == f:
            layers[rank[f]].append(f)
    return rank, cl, layers

def gamma(cl, layers):
    covers = {}
    for layer in layers:
        for f in layer:
            hs = {cl[f | b] for b in bits(ALL ^ f)}
            covers[f] = [(h, (h ^ f) & -(h ^ f)) for h in hs]

    # Pack ascent counts into base 2^40: even the total number of chains
    # is at most 16^9, since each step is determined by its edge label.
    @cache
    def dp(f, last, prev):
        if f == ALL:
            return 1
        val = 0
        for h, label in covers[f]:
            asc = label > last
            if not (asc and (prev or h == ALL)):
                val += dp(h, label, asc) << (40 * asc)
        return val
    val = dp(0, N, False)
    dp.cache_clear()
    assert val >> 200 == 0
    return [(val >> (40*j)) % (1 << 40) for j in range(5)]

def kernel_H(layers):
    # R=(zeta^rev)^sgn, B=zeta^sgn. The signed reversed kernel is R^-1 B.
    # Therefore -bar(kernel)^-1 = T^-1 R, T=(xR-B)/(x-1).
    # Solve T h = R[:,top] by rank; T[F,J]=(-1)^d (1+x+...+x^d).
    ids = [np.array(layer, dtype=np.intp) for layer in layers]
    h = [np.zeros((len(a), 10-k), dtype=object) for k, a in enumerate(ids)]
    for k in range(10):
        h[k][:,-1] = (-1)**(9-k)
    for j in range(9, 0, -1):
        w = 10-j
        z = np.zeros((N, w), dtype=object)
        z[ids[j]] = h[j]
        for i in range(16):
            p = z.reshape(-1, 2, 1 << i, w)
            p[:,0] += p[:,1]
        for k in range(j):
            d = j-k
            block = z[ids[k]] * (-1)**d
            for shift in range(d+1):
                h[k][:,shift:shift+w] -= block
    assert len(h[0]) == 1 and h[0][0,-1] == 0
    return list(h[0][0,:-1])

def sturm(P):
    while P.TC() == 0:
        P = P.exquo(sp.Poly(x, x, domain=sp.QQ))
    Q = P.exquo(P.gcd(P.diff())).monic()
    s = Q.sturm()
    def V(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return Q.degree(), V([p.LC()*(-1)**p.degree() for p in s]), V([p.TC() for p in s])

for i, c in enumerate(reps):
    edges = [e for e in pairs if not c.has_edge(*e)]
    assert len(edges) == 16
    rank, cl, layers = lattice(edges)
    coeff = gamma(cl, layers)
    mu = sum((-1)**f.bit_count() for f in range(N) if rank[f] == 9)
    assert coeff[0] == -mu
    bonds = sum(1 for f in range(N) if f.bit_count() == 4 and rank[f] == 3
                and all(rank[f ^ b] == 3 for b in bits(f)))
    G = sp.Poly.from_list(coeff[::-1], x, domain=sp.QQ)
    H = sp.Poly(sum(a*x**j*(1+x)**(8-2*j) for j,a in enumerate(coeff)), x, domain=sp.QQ)
    direct = kernel_H(layers)
    assert direct == H.all_coeffs()[::-1]
    mask = sum(1 << j for j,e in enumerate(pairs) if c.has_edge(*e))
    print("case", i+1, "cubic mask (lex pairs, bit 0 = 01)", hex(mask),
          "4-bonds", bonds, "flats", sum(map(len,layers)),
          "gamma ascending", coeff, "kernel H ascending", direct,
          "Sturm (squarefree degree,V(-inf),V(0)): G", sturm(G), "H", sturm(H),
          flush=True)
```
