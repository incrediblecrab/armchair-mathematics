```python
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def host_data(n, D):
    hosts = [sum(1 << ((x + t) % n) for x in D) for t in range(n)]
    masks = {}
    for t, h in enumerate(hosts):
        x = h
        while True:
            masks[x] = masks.get(x, 0) | (1 << t)
            if x == 0:
                break
            x = (x - 1) & h
    return hosts, masks, Counter(masks.values())

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

def optimize(weights, parts):
    L, R, E = map(sorted, parts)
    base = L + R
    nl, nb = len(L), len(base)
    universe = (1 << nb) - 1
    w = [weights[m] for m in base]
    bad = [sum(1 << j for j in range(nl, nb) if not (l & base[j]))
           for l in L]
    groups = defaultdict(list)
    for m in E:
        allowed = sum(1 << j for j, b in enumerate(base) if m & b)
        groups[allowed].append(m)
    groups = sorted(((sum(weights[m] for m in ms), a, ms)
                     for a, ms in groups.items()), reverse=True)
    suffix = [0] * (len(groups) + 1)
    for i in reversed(range(len(groups))):
        suffix[i] = suffix[i + 1] + groups[i][0]

    @lru_cache(None)
    def complete(live):
        left = list(indices(live & ((1 << nl) - 1)))
        right = list(indices(live >> nl))
        right = [nl + j for j in right]
        total = sum(w[j] for j in left + right)
        edges = [(i, j) for i in left for j in indices(bad[i] & live)]
        if not edges:
            return total, live, 0
        s, t = nb, nb + 1
        rows = [s] * len(left) + right + [i for i, j in edges]
        cols = left + [t] * len(right) + [j for i, j in edges]
        caps = ([w[i] for i in left] + [w[j] for j in right]
                + [total + 1] * len(edges))
        graph = csr_matrix((np.array(caps, dtype=np.int64), (rows, cols)),
                           shape=(nb + 2, nb + 2))
        flow = maximum_flow(graph, s, t)
        residual = graph - flow.flow
        residual.eliminate_zeros()
        reach = set(breadth_first_order(residual, s, directed=True,
                                        return_predecessors=False).tolist())
        chosen = ([i for i in left if i in reach] +
                  [j for j in right if j not in reach])
        score = sum(w[j] for j in chosen)
        assert score == total - flow.flow_value
        return score, sum(1 << j for j in chosen), int(flow.flow_value)

    best, best_masks = -1, []
    nodes = 0

    def record(value, basebits, ebits):
        nonlocal best, best_masks
        if value > best:
            best = value
            best_masks = ([base[j] for j in indices(basebits)] +
                          [m for i in indices(ebits) for m in groups[i][2]])

    all_live = universe
    for _, allowed, _ in groups:
        all_live &= allowed
    for live, ew, eb, label in [
        (universe, 0, 0, "empty E"),
        (all_live, suffix[0], (1 << len(groups)) - 1, "full E")
    ]:
        score, bb, cut = complete(live)
        record(ew + score, bb, eb)
        print(label, "exception words", ew, "surviving base words",
              score + cut, "matching", cut, "family", ew + score, flush=True)

    def visit(i, live, ew, eb):
        nonlocal nodes
        nodes += 1
        score, bb, _ = complete(live)
        if ew + score + suffix[i] <= best:
            return
        free = [j for j in range(i, len(groups)) if not (bb & ~groups[j][1])]
        record(ew + score + sum(groups[j][0] for j in free), bb,
               eb | sum(1 << j for j in free))
        if ew + score + suffix[i] <= best:
            return
        weight, allowed, _ = groups[i]
        visit(i + 1, live & allowed, ew + weight, eb | (1 << i))
        if live & ~allowed:
            visit(i + 1, live, ew, eb)

    visit(0, universe, 0, 0)
    assert sum(weights[m] for m in best_masks) == best
    assert all(a & b for a in best_masks for b in best_masks)
    print("optimum", best, "branch nodes", nodes, "distinct completions",
          complete.cache_info().currsize, "exception signatures", len(groups),
          flush=True)
    return best, set(best_masks)

def check_pool(n, D, pair, third_test, goal):
    H, M, W = host_data(n, D)
    p, q = (1 << t for t in pair)
    parts = [[], [], []]
    for m in W:
        if m & p:
            parts[0].append(m)
        elif m & q:
            parts[1].append(m)
        elif third_test(m):
            parts[2].append(m)
    assert all(a & b for a in parts[2] for b in parts[2])
    print("n", n, "base shifts", pair, "part word counts",
          [sum(W[m] for m in part) for part in parts], "mask counts",
          list(map(len, parts)), flush=True)
    value, selected = optimize(W, parts)
    words = [x for x, m in M.items() if m in selected]
    assert len(words) == value
    common = (1 << n) - 1
    for m in selected:
        common &= m
    print("common witness shifts of recovered family", list(indices(common)))
    if value >= goal:
        maximal = []
        for x in sorted(words, key=int.bit_count, reverse=True):
            if not any((x & ~y) == 0 for y in maximal):
                maximal.append(x)
        assert all(M[x] & M[y] for x in maximal for y in maximal)
        print("WIN: n, D, maximal omission bitsets", n, sorted(D), maximal)
    return value

D29 = {0, 1, 2, 3, 8, 9, 10, 16, 17, 24}
check_pool(29, D29, (0, 1), lambda m: bool(m & (1 << 8)), 1025)

A = {0, 1, 3}
negA = {(-a) % 7 for a in A}
D35 = {x for x in range(35) if x % 5 == 0
       or (x % 5 == 1 and x % 7 in A)
       or (x % 5 == 2 and x % 7 in negA)}
H, M, W = host_data(35, D35)
eligible = [sum(w for m, w in W.items() if (m >> t) & 1 and m.bit_count() >= 3)
            for t in range(35)]
assert len(set(eligible)) == 1
h = eligible[0]
print("n 35 CRT D", sorted(D35), "words with >=3 witnesses per cube", h,
      "uniform upper bound on >=3-witness words in any proposed pool",
      2*h + (5*h)//3, flush=True)

# Choose five row translates in the same starting column, with two as bases.
T = sum(1 << t for t in (0, 5, 10, 15, 20))
check_pool(35, D35, (0, 5), lambda m: (m & T).bit_count() >= 3, 8193)
```
