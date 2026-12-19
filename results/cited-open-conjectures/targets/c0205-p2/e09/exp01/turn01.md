```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
import networkx as nx

# The five low columns without a low-low entry expand to all eight high
# rows; likewise after transposition. Thus high-high degrees are at most 4.
# A witness with both sides high would leave only 16-13=3 high vertices
# covering the other 13 entries. Three vertices cover at most 12.
# Hence exactly one side is all high. Its size a is at most 5, since a
# low support opposite it needs at least 3 of the 8 high vertices outside.
# a=1,2 are impossible: for a=2 both degree-five neighborhoods would
# equal the entire tight neighborhood, violating uniqueness.
#
# The endpoint on the pure side spends 12-a nonneighbors (7..9);
# the other spends a-1 (2..4). At a common endpoint these expenditures
# are disjoint, out of only 10 nonneighbors. Each vertex pays the big
# cost at most once. In each tree all but one vertex pay once; each pays
# on its edge toward the root. A nonroot cannot have two children.
# Along an arm the pure-side size increases strictly toward the root.
# Thus arm lengths are <=3 and the root spends >= (order-1)+degree.
# A nontrivial tree consequently has order <=9 (order 10 or 11 would
# require root degree <=1, which permits only one arm of length <=3).
pc = int.bit_count

def pack(T, rows, cols, a=None, b=None):
    ci = {y: i for i, y in enumerate(cols)}
    H = tuple(sum(1 << ci[y] for y in T[x]) for x in rows)
    return H, len(cols), None if a is None else (rows.index(a), ci[b])

def rooted_code(T, v, parent, rows, b=None):
    return ("R" if v in rows else "C") + ("*" if v == b else "") + "(" + "".join(
        sorted(rooted_code(T, u, v, rows, b) for u in T[v] if u != parent)
    ) + ")"

ordinary, marked = {}, {}
for n in range(1, 10):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for T in trees:
        if max(dict(T.degree()).values()) > 4:
            continue
        dist = dict(nx.all_pairs_shortest_path_length(T))
        if not any(n - 1 + T.degree(v) <= 10 and max(dist[v].values()) <= 3
                   and all(T.degree(u) <= 2 for u in T if u != v) for v in T):
            continue
        for parity in (0, 1):
            rows = sorted(v for v in T if dist[0][v] % 2 == parity)
            cols = sorted(set(T) - set(rows))
            key = min(rooted_code(T, v, -1, rows) for v in T)
            if key in ordinary:
                continue
            ordinary[key] = pack(T, rows, cols)
            for a in rows:
                for b in cols:
                    if dist[a][b] == 3 and max(T.degree(a), T.degree(b)) <= 3:
                        key2 = rooted_code(T, a, -1, rows, b)
                        marked.setdefault(key2, pack(T, rows, cols, a, b))

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

sets = [(U, tuple(indices(U)), tuple(indices(255 ^ U)))
        for U in range(256) if 3 <= pc(U) <= 5]

def transpose(H):
    return tuple(sum(1 << x for x in range(8) if H[x] >> y & 1)
                 for y in range(8))

def options(H, mark, flip, opts):
    margin = [5 - pc(z) for z in H]
    for U, inside, outside in sets:
        a = len(inside)
        N = repeat = 0
        for x in inside:
            repeat |= N & H[x]
            N |= H[x]
        q = a + 3 - pc(N)  # low supports meeting U
        if not a - ((U >> mark[0]) & 1) <= q <= 6:
            continue  # mixed matching and at least one missed support
        if any(margin[x] > q for x in inside):
            continue
        missed = 7 - q
        load = sum(margin[x] for x in inside)
        available = sum(min(margin[x], missed) for x in outside)
        # j missed triples and b missed quads. If b>0, expansion of
        # those b quads needs b+3 high neighbors outside U.
        if not any(0 <= (b := missed - j) <= 5 - a
                   and 3*j + 4*b <= available
                   and load <= (2-j)*min(3, a) + (5-b)*min(4, a)
                   for j in range(3)):
            continue
        for x in inside:
            unique = H[x] & ~repeat
            if pc(unique) != 1:
                continue
            # Expansion of U-x forces it to see every neighbor of U
            # except y, including all q low columns.
            if load - margin[x] < q:
                continue
            y = unique.bit_length() - 1
            if (x, y) == mark:
                continue
            X, Y = (255 ^ N, missed), (U ^ (1 << x), 0)
            if flip:
                opts[y, x].append((Y, X))
            else:
                opts[x, y].append((X, Y))

def jointly_possible(H, G, mark, opts):
    # Exact DP for the projected witnesses: disjoint ACTUAL high
    # nonneighbor masks, and disjointness capacity for low nonneighbors.
    adj = [[] for _ in range(16)]
    for (x, y), choices in opts.items():
        adj[x].append((8+y, choices))
        adj[8+y].append((x, [(b, a) for a, b in choices]))
    lowcap = [2 + pc(z) for z in H + G]
    seen = set()
    def descend(v, parent, incoming):
        seen.add(v)
        states = {(0, 0)}
        for w, choices in adj[v]:
            if w == parent:
                continue
            offered = descend(w, v, choices)
            states = {(A | B, i+j) for A, i in states for B, j in offered
                      if not A & B and i+j <= lowcap[v]}
            if not states:
                return set()
        if parent == -1:
            return states
        return {up for up, (B, j) in incoming
                if any(not A & B and i+j <= lowcap[v] for A, i in states)}
    return all(descend(v, -1, ()) for v in range(16) if v not in seen)

by_dims = defaultdict(list)
for P, Q in combinations_with_replacement(ordinary.values(), 2):
    by_dims[len(P[0])+len(Q[0]), P[1]+Q[1]].append((P, Q))
counts = Counter()
shards = defaultdict(Counter)
survivors = []
for key, (K, c, mark) in sorted(marked.items()):
    for (P, d, _), (Q, f, _) in by_dims[8-len(K), 8-c]:
        H = K + tuple(z << c for z in P) + tuple(z << (c+d) for z in Q)
        x, y = mark
        assert not H[x] & (1 << y)
        H = H[:x] + (H[x] | (1 << y),) + H[x+1:]
        G = transpose(H)
        opts = {(i, j): [] for i in range(8) for j in indices(H[i])
                if (i, j) != mark}
        assert len(opts) == 13 and max(map(pc, H + G)) <= 4
        options(H, mark, False, opts)
        options(G, mark[::-1], True, opts)
        if not all(opts.values()):
            stage = "missing_individual_witness"
        elif not jointly_possible(H, G, mark, opts):
            stage = "incompatible_projected_witnesses"
        else:
            stage = "needs_common_mixed_blocks"
            survivors.append((H, mark))
        counts[stage] += 1
        shards[key][stage] += 1
print("ordinary component types:", len(ordinary),
      "marked tree shards with a balanced completion:", sum(bool(v) for v in shards.values()))
print("marked forest classes after necessary tree-shape bounds:", sum(counts.values()))
print("outcomes:", dict(counts))
print("outcomes grouped by marked tree order (shards individually keyed by rooted tree):")
by_size = defaultdict(Counter)
for key, val in shards.items():
    K, c, _ = marked[key]
    by_size[len(K)+c].update(val)
for n in sorted(by_size):
    print(n, dict(by_size[n]))
print("survivor count:", len(survivors))
if survivors:
    print("survivors as (eight high-high row masks INCLUDING protected entry, protected (row,col)):")
    for item in survivors[:250]:
        print(item)
```
