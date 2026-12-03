```python
import networkx as nx
import sympy as sp
from functools import lru_cache

N, BITS = 36, 76
Q = 1 << BITS
x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.ZZ)
ONE = X**0

def new(G, v):
    w = len(G)
    G.add_edge(v, w)
    return w

def limbs(t, k, d):
    A = nx.path_graph(d + 1)
    B = A.copy()
    for G in (A, B):
        for _ in range(k):
            new(G, 0)
    for i in range(t):
        connector = new(A, d)
        center = new(A, connector)
        leaves = [new(A, center) for _ in range(t - 1)]
        if i == 0:
            targets = (center, leaves[0])
    for _ in range(t - 1):
        new(B, d)
    center = new(B, d)
    b = [new(B, center) for _ in range(t)][0]
    return A, B, targets, b

def redistributed(k, ell, j):
    G = nx.path_graph(ell)
    for v, m in ((0, k-j), (ell-1, k-j), (1, j), (ell-2, j)):
        for _ in range(m):
            new(G, v)
    return G

def rooted(G, v, parent=-1):
    return tuple(sorted(rooted(G, w, v) for w in G[v] if w != parent))

def key(G):
    return min(rooted(G, v) for v in nx.center(G))

@lru_cache(None)
def pd(tree):
    p, d = X, ONE
    for child in tree:
        h, e = pd(child)
        p, d = p*h - d*e, d*h
    return p, d

def top_two(p):
    # Bipartite symmetry: p=x^s f(x^2). Only positive roots are needed here.
    s = min(i[0] for i, c in p.terms())
    assert all((i[0]-s) % 2 == 0 for i, c in p.terms())
    f = sp.Poly.from_dict({((i[0]-s)//2,): c for i, c in p.terms()},
                          x, domain=sp.ZZ)
    chains = []
    for h, mult in f.sqf_list()[1]:
        chain = []
        for v in h.to_field().sturm():
            z = v.clear_denoms(convert=True)[1].primitive()[1]
            chain.append(tuple(map(int, z.all_coeffs())))
        at_inf = [v[0] > 0 for v in chain]
        vinf = sum(a != b for a, b in zip(at_inf, at_inf[1:]))
        chains.append((int(mult), chain, vinf))

    @lru_cache(None)
    def above(m):
        u = m*m
        total = 0
        for mult, chain, vinf in chains:
            last, changes = 0, 0
            for coeff in chain:
                z = coeff[0]
                for i, c in enumerate(coeff[1:], 1):
                    z = z*u + (c << (2*BITS*i))
                sign = (z > 0) - (z < 0)
                if sign:
                    changes += bool(last and last != sign)
                    last = sign
            total += mult * (changes - vinf)
        return total

    assert above(0) >= 2
    roots = []
    for rank in (1, 2):
        l, r = 0, N*Q
        while r-l > 1:
            m = (l+r)//2
            if above(m) >= rank:
                l = m
            else:
                r = m
        assert above(l) >= rank > above(r)
        roots.append((l, r))
    (l1, u1), (l2, u2) = roots
    return tuple(roots), (l1-u2, u1-l2)

def ratio6(g, h):
    return (10**6*g[0]//h[1], -(-10**6*g[1]//h[0]))

seen, comets = set(), {}
for j in range((N-2)//2+1):
    G = redistributed(j, N-2*j, 0)
    code = key(G)
    if code not in comets:
        comets[code] = top_two(pd(code)[0])
    seen.add(code)
cg = [(j, comets[key(redistributed(j, N-2*j, 0))]) for j in range((N-2)//2+1)]
bestj, (cr, gapC) = min(cg, key=lambda a: a[1][1][1])
assert all(j == bestj or gapC[1] < item[1][0] for j, item in cg)
print("order, scale, best comet j, root intervals, gap interval:",
      N, Q, bestj, cr, gapC)
print("smallest lower bound among other comet gaps:",
      min(item[1][0] for j, item in cg if j != bestj))

for k in range(1, (N-4)//2+1):
    for j in range(1, k):
        seen.add(key(redistributed(k, N-2*k, j)))

params = [(2, 6, 6)]
for t in range(2, 13):
    rem = N-t*(t+3)
    if rem < 2:
        break
    for d in range(rem//2):
        p = (t, rem//2-1-d, d)
        if p not in params:
            params.append(p)

rows, skipped = [], 0
for t, k, d in params:
    A, B, targets, b = limbs(t, k, d)
    pa, da = pd(rooted(A, d))
    pb, db = pd(rooted(B, d))
    assert pa*db == pb*da  # Identical c-resolvents, not just close radii.
    for a, kind in zip(targets, ("center", "unused-leaf")):
        T = nx.disjoint_union(A, B)
        T.add_edge(a, len(A)+b)
        assert len(T) == N and nx.is_tree(T)
        code = key(T)
        if code in seen:
            skipped += 1
            continue
        seen.add(code)
        # At order 36 the previously settled matched heads (both <=10)
        # would require at least 16 consecutive degree-two bridge interiors.
        twos = T.subgraph([v for v in T if T.degree(v) == 2])
        assert max(map(len, nx.connected_components(twos)), default=0) < N-20
        ha, ea = pd(rooted(A, a))
        hb, eb = pd(rooted(B, b))
        det = ha*hb - ea*eb
        assert det == pd(code)[0]
        roots, gap = top_two(det)
        row = (t, k, d, kind, roots, gap, ratio6(gap, gapC))
        rows.append(row)
        if (t,k,d) == (2,6,6) or gap[0] <= gapC[1]:
            print("seed or non-loss (ratio endpoints scaled by 10^6):", row)
print("tested, skipped, strict losses:", len(rows), skipped,
      sum(row[5][0] > gapC[1] for row in rows))
for t in sorted({row[0] for row in rows}):
    print("closest at t =", t, min((r for r in rows if r[0] == t),
                                    key=lambda r: r[5][1]))
```
