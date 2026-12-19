```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

inventory = {
    10: """
1 494b65524044404247 120
1 494d614a4043504247 108
""",
    12: """
1 4b47454b414460633f6f636f 1358
1 4b48414d45436f43474f6060 1180
1 4b48454b414360534b4f3f70 504
1 4b48454b4144404b4b4f3f70 504
1 4b484f4b45436f6347573f70 1008
1 4b48614b41444043485f606f 1356
1 4b49454b4143604b4b4f3f70 504
1 4b49654b423f604347435f70 504
1 4b4a414b515f605f474f5f70 480
1 4b4a5f4b4143604347576f6f 504
1 4b4a6147414360436b4f3f70 480
1 4b4a614b41436043474f5f70 504
1 4b4a614b414362433f4f5f62 504
1 4b4d414b523f6043474f5f70 504
1 4b5155633f436043494f5f77 480
1 4b58454b4140404357533f70 504
1 4b604f6b45436f43474f5f70 1034
2 4b48414b515f60534b4f3f70 720
2 4b49414b515f604b4b4f3f70 720
2 4b4a614b413f604357533f70 720
2 4b603f6d45436f43474f6060 1320
3 4b603f4d45436f4b47574060 1728
"""
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def search(n, cc, code, expected_pm, totals, hist, best):
    g = nx.from_graph6_bytes(bytes.fromhex(code))
    assert len(g) == n and nx.number_connected_components(g) == cc
    rows = [sum(1 << v for v in g[u]) for u in range(n)]
    assert all(r.bit_count() == 3 for r in rows)
    full, m = (1 << n) - 1, n // 2

    # For every X, track vertices having at least one, or at least two,
    # core neighbors in X. This distinguishes zero/one/multiple core exits.
    nb, twice = [0] * (full + 1), [0] * (full + 1)
    for x in range(1, full + 1):
        bit = x & -x
        prev, r = x ^ bit, rows[bit.bit_length() - 1]
        nb[x] = nb[prev] | r
        twice[x] = twice[prev] | (nb[prev] & r)

    cuts = []
    zero = 0
    crosses = [[0] * n for _ in range(n)]
    sole_core = [[0] * n for _ in range(n)]
    for size in (0, 1, 2):
        for deleted in combinations(range(n), size):
            s = sum(1 << u for u in deleted)
            alive = full ^ s
            x = (alive - 1) & alive
            while x:
                y = alive ^ x
                b = nb[x] & y
                if b == 0 or (b & (b - 1) == 0 and not twice[x] & b):
                    flag = 1 << len(cuts)
                    cuts.append((s, x, y))
                    if b:
                        v = b.bit_length() - 1
                        u = (rows[v] & x).bit_length() - 1
                        sole_core[u][v] |= flag
                    else:
                        zero |= flag
                    for u in bits(x):
                        for v in bits(y):
                            crosses[u][v] |= flag
                x = (x - 1) & alive

    elig = [sum(1 << v for v in range(n) if crosses[u][v] & zero)
            for u in range(n)]
    assert all(not (e & r) for e, r in zip(elig, rows))

    @lru_cache(None)
    def pm(mask):
        if not mask:
            return 1
        b = mask & -mask
        return sum(pm(mask ^ b ^ (1 << v))
                   for v in bits(elig[b.bit_length() - 1] & mask))
    assert pm(full) == expected_pm

    forest_count = strong_count = 0
    for tails in combinations(range(n), m):
        heads = full ^ sum(1 << u for u in tails)
        core = [(u, v) for u in tails for v in bits(rows[u] & heads)]
        # A forest on n endpoint copies has at most n-1 edges, m from M.
        if len(core) > m - 1:
            continue
        order = sorted(tails, key=lambda u: (elig[u] & heads).bit_count())
        match = []
        owner = [-1] * n

        def visit(i, unused):
            nonlocal forest_count, strong_count
            if i < m:
                u = order[i]
                for v in bits(elig[u] & unused):
                    owner[v] = u
                    match.append((u, v))
                    visit(i + 1, unused ^ (1 << v))
                    match.pop()
                return

            # Contract all matching edges. Parallel edges after contraction
            # are a cycle too; union-find detects them without deduplication.
            parent = list(range(n))
            def root(u):
                while u != parent[u]:
                    u = parent[u]
                return u
            for u, v in core:
                a, b = root(u), root(owner[v])
                if a == b:
                    return
                parent[a] = b
            forest_count += 1

            covered = multiple = 0
            for u, v in match:
                w = crosses[u][v]
                multiple |= covered & w
                covered |= w
            # Every proper nonempty X must have an exit after every deletion.
            if zero & ~covered:
                return
            strong_count += 1

            wm = [crosses[u][v] & zero & ~multiple for u, v in match]
            wc = [sole_core[u][v] & ~covered for u, v in core]
            a, b = sum(map(bool, wm)), sum(map(bool, wc))
            q = len(core)
            hist[cc, a, b, q] += 1
            missing = m + q - a - b
            scores = {"fewest_missing": (-missing, a, b),
                      "most_matching": (a, -missing, b),
                      "most_core": (b, -missing, a)}
            for label, score in scores.items():
                if label in best and score <= best[label][0]:
                    continue
                witnesses = []
                for arc, w in zip(match + core, wm + wc):
                    if w:
                        s, x, y = cuts[(w & -w).bit_length() - 1]
                        witnesses.append((arc, tuple(bits(s)), tuple(bits(x))))
                    else:
                        witnesses.append((arc, None, None))
                best[label] = (score, code, sorted(g.edges()), tuple(match),
                               (a, m, b, q), witnesses)

        visit(0, heads)

    totals[cc, "eligible_orientations"] += expected_pm * 2**m
    totals[cc, "forest"] += forest_count
    totals[cc, "forest_and_strong"] += strong_count
    print("core", code, "forest", forest_count, "strong among forest", strong_count)

for n, text in inventory.items():
    totals, hist, best = Counter(), Counter(), {}
    print("ORDER", n)
    for line in text.strip().splitlines():
        c, code, p = line.split()
        search(n, int(c), code, int(p), totals, hist, best)
    print("totals by component count:", sorted(totals.items()))
    print("joint histogram (components, critical M, critical heavy core, total heavy core):",
          sorted(hist.items()))
    print("counterexamples:", sum(count for (_, a, b, q), count in hist.items()
                                  if a == n // 2 and b == q))
    seen = set()
    for label, (score, code, edges, match, counts, witnesses) in best.items():
        print(label, "counts (critical M, total M, critical core, total core):", counts)
        if (code, match) not in seen:
            print("undirected core:", edges, "oriented matching:", match)
            print("per-heavy-arc (arc, deleted S, sole-exit side X), None = removable:",
                  witnesses)
            seen.add((code, match))
```
