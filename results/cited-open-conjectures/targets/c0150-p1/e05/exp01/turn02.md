```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial
from struct import pack
import networkx as nx

unrooted_counts = (1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741)
rooted_counts = (1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811)

branch_ids = {}
def root_orbits(adj):
    @cache
    def branch(u, parent):
        children = tuple(sorted(branch(v, u) for v in adj[u] if v != parent))
        return branch_ids.setdefault(children, len(branch_ids) + 1)

    representatives = {}
    for u, neighbors in enumerate(adj):
        profile = tuple(sorted(branch(v, u) for v in neighbors))
        representatives.setdefault(profile, u)
    branch.cache_clear()
    return representatives

def difference(a, b):
    # Cancel common branches with multiplicity; both inputs are sorted.
    i = j = 0
    plus, minus = [], []
    while i < len(a) and j < len(b):
        if a[i] == b[j]:
            i += 1
            j += 1
        elif a[i] < b[j]:
            plus.append(a[i])
            i += 1
        else:
            minus.append(b[j])
            j += 1
    plus.extend(a[i:])
    minus.extend(b[j:])
    return plus, minus

def join_sides(a, u, b, v):
    offset = len(a)
    adj = [list(row) for row in a] + [[offset + x for x in row] for row in b]
    adj[u].append(offset + v)
    adj[offset + v].append(u)
    return adj

def canonical(adj):
    @cache
    def rooted(u, parent):
        return tuple(sorted(rooted(v, u) for v in adj[u] if v != parent))
    code = min(rooted(u, -1) for u in range(len(adj)))
    rooted.cache_clear()
    return code

def cleared_coefficients(adj):
    n = len(adj)
    K = n * (n - 1) // 2
    # Up to degree K, F is bounded coefficientwise by unrestricted colorings;
    # multiplying by D_n increases the absolute bound by at most 2^n.
    bound = (1 << n) * comb(K + n - 1, n - 1)
    w = bound.bit_length() + 2
    base = 1 << w
    mask = (1 << (w * (K + 1))) - 1
    inv = [0] + [sum(1 << (w * d) for d in range(0, K + 1, j))
                 for j in range(1, n + 1)]

    def evaluate(u, parent):
        poly = [0, 1]
        for v in adj[u]:
            if v == parent:
                continue
            child, f = evaluate(v, u)
            product = [0] * (len(poly) + len(child) - 1)
            for i in range(1, len(poly)):
                product[i] += poly[i] * f
                for j in range(1, len(child)):
                    product[i+j] -= poly[i] * child[j]
            poly = [x & mask for x in product]
        return poly, sum(x * inv[j] for j, x in enumerate(poly)) & mask

    _, value = evaluate(0, -1)
    for j in range(1, n + 1):
        value = (value - (value << (w * j))) & mask
    coeffs = []
    for _ in range(K + 1):
        digit = value & (base - 1)
        if digit > base // 2:
            digit -= base
        assert abs(digit) <= bound
        coeffs.append(digit)
        value = (value - digit) >> w
    # D_n clears each edge-subset denominator; each quotient has degree K.
    assert sum(coeffs) == factorial(n)
    return coeffs

assert cleared_coefficients([[1], [0]]) == [0, 2]

def edge_list(adj):
    return [(u, v) for u, row in enumerate(adj) for v in row if u < v]

sides = []
first, additional = {}, {}
matches_by_order, noniso_by_order = Counter(), Counter()
certified = same_tree_matches = different_tree_matches = total_differences = 0

def compare_records(old, new):
    global certified, same_tree_matches, different_tree_matches
    ia, ib = old >> 8, new >> 8
    u, up = (old >> 4) & 15, old & 15
    v, vp = (new >> 4) & 15, new & 15
    a, b = sides[ia], sides[ib]
    n = len(a) + len(b)
    matches_by_order[n] += 1
    if ia == ib:
        same_tree_matches += 1
    else:
        different_tree_matches += 1
    # M(a,u)-M(a,up) = M(b,v)-M(b,vp).
    g = join_sides(a, u, b, vp)
    h = join_sides(a, up, b, v)
    if canonical(g) == canonical(h):
        return
    noniso_by_order[n] += 1
    diff = [x-y for x, y in zip(cleared_coefficients(g), cleared_coefficients(h))]
    if any(diff):
        raise AssertionError(("structural identity failed", edge_list(g), edge_list(h), diff))
    certified += 1
    if certified == 1:
        print("CERTIFIED: order, edges G, edges H, D_n*(F(G)-F(H)):",
              n, edge_list(g), edge_list(h), 0, flush=True)

print("side order | sides | root orbits | unordered inequivalent-root pairs | new difference keys",
      flush=True)
for n in range(1, 16):
    before_sides, before_keys = len(sides), len(first)
    norbits = ndiff = 0
    graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for g in graphs:
        adj = tuple(tuple(g[u]) for u in range(n))
        side = len(sides)
        sides.append(adj)
        reps = root_orbits(adj)
        norbits += len(reps)
        for (a, u), (b, v) in combinations(reps.items(), 2):
            pos, neg = difference(a, b)
            assert pos and neg
            if n <= 8:
                assert Counter(pos) == Counter(a) - Counter(b)
                assert Counter(neg) == Counter(b) - Counter(a)
            if pos > neg:
                pos, neg, u, v = neg, pos, v, u
            # IDs start at 1, so the separator 0 makes this an injective key.
            key = pack(f"<{len(pos)+len(neg)+1}H", *pos, 0, *neg)
            record = (side << 8) | (u << 4) | v
            old = first.get(key)
            if old is None:
                first[key] = record
            else:
                compare_records(old, record)
                for previous in additional.get(key, ()):
                    compare_records(previous, record)
                additional.setdefault(key, []).append(record)
            ndiff += 1
    assert len(sides) - before_sides == unrooted_counts[n-1]
    assert norbits == rooted_counts[n-1]
    total_differences += ndiff
    print(n, len(sides)-before_sides, norbits, ndiff, len(first)-before_keys, flush=True)

assert total_differences == len(first) + sum(map(len, additional.values()))
assert sum(matches_by_order.values()) == sum(len(v)*(len(v)+1)//2 for v in additional.values())
print("total sides, root orbits, root-pair records, distinct signed keys up to sign:",
      len(sides), sum(rooted_counts), total_differences, len(first))
print("A record matched with itself only interchanges the two copies of its side.")
print("matches between distinct records (same underlying side, different underlying sides):",
      same_tree_matches, different_tree_matches)
print("matches by join order:", sorted(matches_by_order.items()))
print("nonisomorphic survivors by join order:", sorted(noniso_by_order.items()))
print("exact zero-difference nonisomorphic pairs:", certified)
```
