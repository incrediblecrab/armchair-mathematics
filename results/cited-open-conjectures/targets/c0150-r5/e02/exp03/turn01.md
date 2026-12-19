```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx

P = 998244353
Q = (3, 9)
L = {q: [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, 62)] for q in Q}

def parents(G):
    order, par = [0], [-1]
    for i, v in enumerate(order):
        for u in G[v]:
            if i == 0 or u != order[par[i]]:
                order.append(u)
                par.append(i)
    assert len(par) == len(G)
    return tuple(par)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return c

def lap_char(par):
    n = len(par)
    children = Counter(par[1:])
    # f is the subtree determinant in xI-L; g deletes its root,
    # retaining the original diagonal degrees in both minors.
    f = [[-(children[v] + int(v != 0)), 1] for v in range(n)]
    g = [[1] for v in range(n)]
    for v in range(n-1, 0, -1):
        u = par[v]
        h = mul(f[u], f[v])
        for j, x in enumerate(mul(g[u], g[v])):
            h[j] -= x
        f[u], g[u] = h, mul(g[u], f[v])
    h = tuple(f[0])
    assert (h[0], h[1], h[-2], h[-1]) == (0, (-1)**(n-1)*n, -2*(n-1), 1)
    return h

def decorate(base, r):
    par, original = [-1], [0]
    for u in base[1:]:
        mid = len(par)
        par.append(original[u])
        original.append(len(par))
        par.append(mid)
        par.extend([mid]*r)
    assert len(par) == 1 + (2+r)*(len(base)-1)
    return tuple(par)

def stable(par, q):
    ell = L[q]
    f = [[0, 1] for _ in par]
    for v in reversed(range(len(par))):
        a = f[v]
        s = sum(x*ell[j] for j, x in enumerate(a)) % P
        if v == 0:
            return s
        u = par[v]
        # Multiply the parent's conditional sum by S_v - F_v(z).
        f[u] = [x % P for x in mul(f[u], [s] + [-x for x in a[1:]])]

def edges(par):
    return [(u, v) for v, u in enumerate(par) if v]

def canonical(par):
    G = nx.Graph(edges(par))
    def code(v, parent):
        return "(" + "".join(sorted(code(w, v) for w in G[v] if w != parent)) + ")"
    return min(code(v, None) for v in G)

known_counts = (235, 551, 1301, 3159, 7741, 19320)
totals = Counter()
sample_shown = False
for m, expected in zip(range(11, 17), known_counts):
    groups = defaultdict(list)
    for G in nx.nonisomorphic_trees(m):
        par = parents(G)
        groups[lap_char(par)].append(par)
    hist = Counter(len(group) for group in groups.values())
    assert sum(k*c for k, c in hist.items()) == expected
    pair_count = sum(k*(k-1)//2*c for k, c in hist.items())
    print("order", m, "trees", expected, "class_size_histogram", sorted(hist.items()),
          "cospectral_base_pairs", pair_count, flush=True)
    stats = [[0, 0, 0, 0] for _ in range(3)]
    for chi, group in groups.items():
        if len(group) < 2:
            continue
        sample = not sample_shown
        if sample:
            print("sample_base_edges", [edges(t) for t in group[:2]],
                  "common_chi_ascending", chi)
        for r in range(3):
            trees = [decorate(t, r) for t in group]
            sig = [tuple(stable(t, q) for q in Q) for t in trees]
            if sample:
                print("sample", "r", r, "n", len(trees[0]), "residues", sig[:2])
            for i, j in combinations(range(len(group)), 2):
                a, b = sig[i], sig[j]
                stats[r][0] += 1
                stats[r][1] += a[0] == b[0]
                stats[r][2] += a[1] == b[1]
                stats[r][3] += a == b
                if a == b:
                    print("DOUBLE_TIE", m, r, a, "edges", edges(trees[i]), edges(trees[j]),
                          "codes", canonical(trees[i]), canonical(trees[j]), flush=True)
        sample_shown = True
    for r, (pairs, tie3, tie9, both) in enumerate(stats):
        assert pairs == pair_count
        totals.update(pairs=pairs, tie3=tie3, tie9=tie9, both=both)
        print("r", r, "decorated_order", 1+(2+r)*(m-1),
              "pairs", pairs, "tie3", tie3, "tie9", tie9, "both", both)
print("TOTAL", dict(totals), flush=True)
```
