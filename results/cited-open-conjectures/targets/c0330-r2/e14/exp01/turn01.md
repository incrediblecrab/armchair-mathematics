```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def add(A, u, v):
    A[u] |= 1 << v
    A[v] |= 1 << u

def path_exists(A, pool, k, required, required_edge):
    if pool.bit_count() < k or required & ~pool:
        return False

    @lru_cache(None)
    def dfs(u, used, edge_seen):
        if used.bit_count() == k:
            return required & ~used == 0 and edge_seen
        for v in bits(A[u] & pool & ~used):
            if dfs(v, used | (1 << v),
                   edge_seen or ((1 << u) | (1 << v)) == required_edge):
                return True
        return False

    return any(dfs(u, 1 << u, not required_edge) for u in bits(pool))

def repair_roles(A, x, v, s, k):
    # Enumerate exactly the copies that use xv as a required target edge.
    pair = (1 << x) | (1 << v)
    possible = (A[x] & A[v]) | pair
    roles = set()
    for centers in combinations(bits(possible), s):
        S = sum(1 << u for u in centers)
        if any((S ^ (1 << u)) & ~A[u] for u in centers):
            continue
        pool = ((1 << len(A)) - 1) ^ S
        for u in centers:
            pool &= A[u]
        required = pair & ~S
        if path_exists(A, pool, k, required, pair if required == pair else 0):
            roles.add((x in centers, v in centers))
    return roles

atlas = [g for g in nx.graph_atlas_g() if len(g) and nx.is_connected(g)]
components = [g for g in atlas if len(g) <= 6]
for order in range(7, 13):
    components.extend(nx.nonisomorphic_trees(order))

# Direct root-repair test on unmarked components. Deliberately omit the
# maximum-complement-degree filter: it would exclude unmarked trees outright.
# s=4; x=0, a=1, b=2, L=3..6, J starts at 7. H is two disjoint 2-stars.
rows = defaultdict(Counter)
for g in components:
    g = nx.convert_node_labels_to_integers(g)
    t = len(g)
    tree = g.number_of_edges() == t - 1
    A = [0] * (7 + t)
    for u in range(1, 7):
        add(A, 0, u)
    add(A, 1, 2)
    for i, j in combinations(range(3, 7), 2):
        add(A, i, j)
    for ell in range(3, 7):
        add(A, 1 if ell >= 5 else 2, ell)
        for u in range(t):
            add(A, ell, 7 + u)
    for u, v in g.edges():
        add(A, 7 + u, 7 + v)

    @lru_cache(None)
    def longest(u, used):
        return 1 + max((longest(v, used | (1 << v))
                        for v in g[u] if not used & (1 << v)), default=0)

    starts = [longest(u, 1 << u) for u in range(t)]
    for k in (5, 6, 7, 8):
        if max(starts) >= k:
            continue
        row = rows[k, "tree" if tree else "cyclic"]
        row["components"] += 1
        all_repair = True
        for u in range(t):
            v = 7 + u
            add(A, 0, v)
            roles = repair_roles(A, 0, v, 4, k)
            A[0] ^= 1 << v
            A[v] ^= 1
            expect = starts[u] >= k - 1
            assert not any(x_center for x_center, _ in roles)
            assert ((False, False) in roles) == expect
            assert bool(roles) == expect, (k, list(g.edges()), u, roles)
            row["vertex_tests"] += 1
            row["repairs"] += bool(roles)
            row["v_center_possible"] += (False, True) in roles
            all_repair &= bool(roles)
        row["all_vertices_repair"] += all_repair
        assert not (tree and all_repair)
    longest.cache_clear()

print("ROOT REPAIRS: k, type, components, vertex_tests, repairs, "
      "v_center_possible, all_vertices_repair")
for key, row in sorted(rows.items()):
    print(*key, *(row[f] for f in ("components", "vertex_tests", "repairs",
                                   "v_center_possible", "all_vertices_repair")))

# All H up to exchanging a,b and permuting L. For each missing i-ell,
# compute exactly how much of a common K_s can lie in B, not counting x.
print("COVER REPAIRS: s, H_types, missing_edges_tested, edges_needing_only_d-1, "
      "cover_vertices_with_no_edge_forcing_d")
for s in range(4, 13):
    counts = Counter()
    B = range(s + 2)
    for a_only in range(s + 1):
        for b_only in range(min(a_only, s - a_only) + 1):
            types = [1]*a_only + [2]*b_only + [3]*(s-a_only-b_only)
            for ab in (0, 1):
                H = ([(0, 1)] if ab else []) + [
                    (i, j) for j, typ in enumerate(types, 2)
                    for i in (0, 1) if typ & (1 << i)]
                covers = [c for c in combinations(B, 2)
                          if all(u in c or v in c for u, v in H)]
                if covers != [(0, 1)]:
                    continue
                counts["types"] += 1
                A = [0] * (s + 2)
                for u, v in combinations(B, 2):
                    if (u, v) not in H:
                        add(A, u, v)

                @lru_cache(None)
                def omega(mask):
                    if not mask:
                        return 0
                    b = mask & -mask
                    rest = mask ^ b
                    return max(omega(rest),
                               1 + omega(rest & A[b.bit_length()-1]))

                for i in (0, 1):
                    missing = [v for u, v in H if u == i and v >= 2]
                    d = len(missing)
                    assert d >= 2
                    needs = []
                    for ell in missing:
                        w = omega(A[i] & A[ell])
                        assert 1 + w < s  # No common K_s can use x.
                        needs.append(s - w)
                        assert s - w >= d - int(d == s)
                        counts["edges"] += 1
                        counts["short"] += s - w < d
                    counts["no_strong"] += max(needs) < d
                omega.cache_clear()
    print(s, *(counts[f] for f in ("types", "edges", "short", "no_strong")))

# Test the charging step separately on all connected atlas graphs through
# seven vertices. Pick ordered witness cliques, possibly overlapping or absent.
# For size >=3 allow the more expensive exceptional charge of the full size.
cases = overlaps = 0
minimum = {}
for g in atlas:
    t, e = len(g), g.number_of_edges()
    tree = e == t - 1
    cliques = [0] + [sum(1 << u for u in Q) for Q in nx.enumerate_all_cliques(g)
                     if len(Q) >= 2]
    for U in cliques:
        for V in cliques:
            sizes = (U.bit_count(), V.bit_count())
            tokens = (U | V).bit_count() + (U & V).bit_count()
            if tree and not tokens:
                tokens = 1
            charge = sum(z - int(z == 2) for z in sizes)
            slack = tokens - (t - e) - charge
            assert slack >= 0, (list(g.edges()), U, V, slack)
            key = ("tree" if tree else "cyclic", sum(bool(z) for z in sizes))
            minimum[key] = min(minimum.get(key, slack), slack)
            cases += 1
            overlaps += bool(U & V)
print("COMPONENT CHARGES: ordered_cases, overlapping_cases, minimum_slack_by_type")
print(cases, overlaps, sorted(minimum.items()))
```
