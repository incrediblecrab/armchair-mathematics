```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import networkx as nx

p = 998244353
points = (3, 9)
inv = {q: [0] + [pow(1 - pow(q, j, p), -1, p) for j in range(1, 26)]
       for q in points}
D = {q: [1] for q in points}
for q in points:
    for j in range(1, 26):
        D[q].append(D[q][-1] * (1 - pow(q, j, p)) % p)

def rootings(G):
    @cache
    def branch(v, parent):
        return tuple(sorted(branch(w, v) for w in G[v] if w != parent))
    result = {v: branch(v, None) for v in G}
    branch.cache_clear()
    return result

@cache
def size(t):
    return 1 + sum(map(size, t))

def attach(t, k):
    return tuple(sorted((*t, k)))

@cache
def free(t):
    if not t:
        return t
    b = max(t, key=size)
    imbalance = 2 * size(b) - size(t)
    if imbalance < 0:
        return t
    rest = list(t)
    rest.remove(b)
    rerooted = attach(b, tuple(rest))
    return min(t, rerooted) if imbalance == 0 else free(rerooted)

def text(t):
    return "(" + "".join(map(text, t)) + ")"

@cache
def fp(t, q):
    f = [0, 1]
    for b in t:
        g, total = fp(b, q)
        factor = (total,) + tuple(-a for a in g[1:])
        out = [0] * (len(f) + len(factor) - 1)
        for i, a in enumerate(f[1:], 1):
            for j, v in enumerate(factor):
                out[i+j] += a*v
        f = [v % p for v in out]
    return tuple(f), sum(a*inv[q][i] for i, a in enumerate(f)) % p

def projection(u, v, q):
    a, su = fp(u, q)
    b, sv = fp(v, q)
    assert su == sv and a[1] == b[1]
    return [0] + [sum((a[i]-b[i])*inv[q][i+j] for i in range(1, len(a))) % p
                  for j in range(1, 11)]

def residue(proj, k, q):
    return sum(a*b for a, b in zip(proj, fp(k, q)[0])) % p

limbs = {m: sorted({t for G in nx.nonisomorphic_trees(m)
                    for t in rootings(G).values()}) for m in range(7, 11)}
assert [len(x) for x in limbs.values()] == [48, 115, 286, 719]
print("Rooted limbs by order:", {m: len(ts) for m, ts in limbs.items()})
print("h hosts qualifying_hosts orbit_pairs vertex_pairs graft_comparisons "
      "ties3 ties9 double_ties product_squared_cleared3 product_squared_cleared9")
for h, expected in zip(range(11, 16), (235, 551, 1301, 3159, 7741)):
    nh = good = nop = nvp = tests = ties3 = ties9 = both = 0
    products = [1, 1]
    for H in nx.nonisomorphic_trees(h):
        nh += 1
        roots = rootings(H)
        multiplicity = Counter(roots.values())
        groups = defaultdict(list)
        for t in sorted(multiplicity):
            groups[tuple(sorted(free(b) for b in t))].append(t)
        pairs = [uv for group in groups.values() for uv in combinations(group, 2)]
        if not pairs:
            continue
        good += 1
        nop += len(pairs)
        for u, v in pairs:
            nvp += multiplicity[u]*multiplicity[v]
            proj = {q: projection(u, v, q) for q in points}
            for m, ks in limbs.items():
                if h+m < 20:
                    continue
                for index, k in enumerate(ks):
                    vals = [residue(proj[q], k, q) for q in points]
                    if index == 0:
                        for q, x in zip(points, vals):
                            assert (fp(attach(v, k), q)[1] -
                                    fp(attach(u, k), q)[1]) % p == x
                    tests += 1
                    ties3 += vals[0] == 0
                    ties9 += vals[1] == 0
                    for i, q in enumerate(points):
                        r = vals[i]*D[q][h+m] % p
                        products[i] = products[i]*r*r % p
                    if vals == [0, 0]:
                        both += 1
                        a = next(i for i in roots if roots[i] == u)
                        b = next(i for i in roots if roots[i] == v)
                        print("SURVIVOR host edges", sorted(H.edges()), "K", text(k),
                              "graft edges", (a, h), (b, h), "(K root numbered h)",
                              "free codes", text(free(attach(u, k))),
                              text(free(attach(v, k))), flush=True)
    assert nh == expected
    print(h, nh, good, nop, nvp, tests, ties3, ties9, both, *products, flush=True)

# Independent integer check: proper colorings with weight <= B use only colors 0..B.
B = 24
@cache
def color_prefix(t):
    branches = [color_prefix(b) for b in t]
    rows = []
    for c in range(B+1):
        row = [0]*(B+1)
        row[c] = 1
        for cond, total in branches:
            factor = [x-y for x, y in zip(total, cond[c])]
            out = [0]*(B+1)
            for i, x in enumerate(row):
                if x:
                    for j in range(B+1-i):
                        out[i+j] += x*factor[j]
            row = out
        rows.append(row)
    return rows, list(map(sum, zip(*rows)))

for blocks, m in ((3, 9), (4, 7)):
    H = nx.Graph()
    for i in range(blocks):
        a = 3*i
        H.add_edges_from(((a, a+1), (a+1, a+2)))
        if i+1 < blocks:
            x = 3*blocks+i
            H.add_edges_from(((a+1, x), (x, a+3)))
    roots = rootings(H)
    u, v = roots[3*blocks], roots[4*blocks-2]
    assert u != v and sorted(map(free, u)) == sorted(map(free, v))
    k = ()
    for _ in range(m-1):
        k = (k,)
    A, C = attach(u, k), attach(v, k)
    pa, pc = color_prefix(A)[1], color_prefix(C)[1]
    first = next(((i, a, b) for i, (a, b) in enumerate(zip(pa, pc)) if a != b), None)
    print("SEED blocks, endpoint-rooted path order:", blocks, m,
          "first (degree, x1 count, x_last count) through", B, ":", first,
          "D_n*(P_xlast-P_x1) at 3,9:",
          [D[q][size(A)]*(fp(C,q)[1]-fp(A,q)[1]) % p for q in points])
```
