```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
import numpy as np

P = 998244353
points = (3, 243)
max_n = 1 + 4 * (15 - 1)
inv = {q: [0] + [pow((1 - pow(q, j, P)) % P, -1, P)
                  for j in range(1, max_n + 1)] for q in points}

def table_buckets(m):
    i = np.arange(1 << m, dtype=np.uint16)
    gray = i ^ (i >> 1)
    bits = [(gray >> v) & 1 for v in range(m)]
    base = sum(bits) * (m * m)
    # Each edge adds m if both endpoints are in A, 1 if both are outside.
    edge = {(u, v): m * (bits[u] & bits[v]) + (1 - (bits[u] | bits[v]))
            for u, v in combinations(range(m), 2)}
    # Complement symmetry determines the upper half of the full table.
    # An induced forest on k>0 vertices has at most k-1 edges.
    keep = np.array([k*m*m + a*m + b for k in range(m//2 + 1)
                     for a in range(max(k, 1)) for b in range(m-k)])
    groups = defaultdict(list)
    for G in nx.nonisomorphic_trees(m):
        E = tuple(sorted((min(u,v), max(u,v)) for u,v in G.edges()))
        codes = base.copy()
        for e in E:
            codes += edge[e]
        tab = np.bincount(codes, minlength=(m+1)*m*m).reshape(m+1, m, m)
        assert np.array_equal(tab, tab[::-1].transpose(0, 2, 1))
        key = tab.ravel()[keep].astype(np.uint16).tobytes()
        groups[key].append(E)
    return groups

def subdivide(m, E, L):
    adj = [[] for _ in range(m)]
    for u, v in E:
        for _ in range(L-1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        adj[u].append(v)
        adj[v].append(u)
    assert len(adj) == 1 + L*(m-1)
    return adj

def stable(adj, q, root=0):
    def visit(v, parent):
        B = [0, 1]
        for u in adj[v]:
            if u == parent:
                continue
            C, S = visit(u, v)
            factor = [S] + [-c for c in C[1:]]
            out = [0] * (len(B) + len(C) - 1)
            for i, b in enumerate(B):
                if b:
                    for j, f in enumerate(factor):
                        out[i+j] += b*f
            B = [b % P for b in out]
        return B, sum(b*d for b,d in zip(B, inv[q])) % P
    return visit(root, -1)[1]

def unrooted_code(adj):
    def rooted(v, p):
        return "(" + "".join(sorted(rooted(u,v) for u in adj[v] if u != p)) + ")"
    return min(rooted(v,-1) for v in range(len(adj)))

expected = (106, 235, 551, 1301, 3159, 7741)
first_example = None
total_pairs = total_tests = total_survivors = 0
for m, expected_count in zip(range(10,16), expected):
    groups = table_buckets(m)
    sizes = Counter(map(len, groups.values()))
    assert sum(k*c for k,c in sizes.items()) == expected_count
    twins = [g for g in groups.values() if len(g) > 1]
    pairs = sum(len(g)*(len(g)-1)//2 for g in twins)
    total_pairs += pairs
    print("CORE", m, "trees", expected_count, "distinct_tables", len(groups),
          "nonsingleton_sizes", sorted((k,c) for k,c in sizes.items() if k>1),
          "equal_table_pairs", pairs, flush=True)
    if not pairs:
        continue
    for L in (2,3,4):
        n = 1 + L*(m-1)
        if n < 20:
            continue
        ties = [0, 0]
        products = [1, 1]
        both = 0
        for g in twins:
            trees = [subdivide(m,E,L) for E in g]
            values = [tuple(stable(T,q) for q in points) for T in trees]
            for a,b in combinations(range(len(g)),2):
                for h in range(2):
                    d = (values[a][h] - values[b][h]) % P
                    ties[h] += (d == 0)
                    products[h] = products[h] * d*d % P
                if first_example is None:
                    first_example = (m,g[a],g[b])
                    print("EXAMPLE cores", first_example, flush=True)
                if (m,g[a],g[b]) == first_example:
                    assert unrooted_code(trees[a]) != unrooted_code(trees[b])
                    assert values[a] == tuple(stable(trees[a],q,n-1) for q in points)
                    print("EXAMPLE L,n", L,n, "residues_at_(3,243)",
                          values[a], values[b], flush=True)
                if values[a] == values[b]:
                    both += 1
                    ca, cb = unrooted_code(trees[a]), unrooted_code(trees[b])
                    assert ca != cb
                    print("NEEDS_INTEGER_NUMERATORS", m,L,g[a],g[b],ca,cb,values[a],
                          flush=True)
        total_tests += pairs
        total_survivors += both
        print("SUBDIVISION m,L,n", (m,L,n), "pairs", pairs, "ties_at_(3,243)", ties,
              "ties_at_both", both, "products_of_squared_differences", products, flush=True)
print("TOTAL core_pairs,subdivision_pairs,modular_survivors",
      total_pairs,total_tests,total_survivors, flush=True)
```
