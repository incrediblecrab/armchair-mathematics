```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import networkx as nx

def cycle_key(T, u, v):
    path = nx.shortest_path(T, u, v)
    cycle = set(path)

    def rooted(x, parent):
        return "(" + "".join(sorted(rooted(y, x) for y in T[x]
                                    if y != parent and y not in cycle)) + ")"

    seq = tuple(rooted(x, None) for x in path)
    return min(s[i:] + s[:i] for s in (seq, seq[::-1]) for i in range(len(s)))

def first_bits(mask, count):
    out = 0
    for _ in range(count):
        bit = mask & -mask
        assert bit
        out |= bit
        mask ^= bit
    return out

def ids(mask):
    return tuple(i for i in range(15) if mask >> i & 1)

def classify(n, E):
    full = (1 << n) - 1
    adj = [0] * n
    nbr = [[] for _ in range(n)]
    edge = [[0] * n for _ in range(n)]
    for i, (x, y) in enumerate(E):
        adj[x] |= 1 << y
        adj[y] |= 1 << x
        nbr[x].append(y)
        nbr[y].append(x)
        edge[x][y] = edge[y][x] = 1 << i

    @lru_cache(None)
    def matching(mask):
        if not mask:
            return 0
        scan = mask
        while scan:
            xbit = scan & -scan
            scan ^= xbit
            x = xbit.bit_length() - 1
            choices = adj[x] & mask
            if not choices:
                return matching(mask ^ xbit)
            if choices & (choices - 1) == 0:
                break
        # A leaf edge is safe. With no leaf or isolate the residual is a
        # cycle, and any of its edges belongs to a maximum matching.
        ybit = choices & -choices
        y = ybit.bit_length() - 1
        return edge[x][y] | matching(mask ^ xbit ^ ybit)

    nu = matching(full).bit_count()
    wedges = [(edge[x][c] | edge[c][y], (1 << x) | (1 << c) | (1 << y), x, y)
              for c in range(n) for x, y in combinations(nbr[c], 2)]
    if nu >= 7:
        return "7K2", nu, None
    if any(matching(full ^ v).bit_count() >= 5 for _, v, _, _ in wedges):
        return "P3+5K2", nu, None

    repairs = {}
    if nu >= 6:
        for w, v, x, y in wedges:
            for a in (x, y):
                for b in nbr[a]:
                    if v >> b & 1:
                        continue
                    m = matching(full ^ v ^ (1 << b))
                    if m.bit_count() >= 4:
                        repairs[w] = w | edge[a][b] | first_bits(m, 4)
                        break
                if w in repairs:
                    break
    if nu >= 5:
        for (w, v, _, _), (z, t, _, _) in combinations(wedges, 2):
            if v & t or (w in repairs and z in repairs):
                continue
            m = matching(full ^ (v | t))
            if m.bit_count() >= 3:
                witness = w | z | first_bits(m, 3)
                repairs[w] = repairs[z] = witness
    matching.cache_clear()
    return "free", nu, repairs

def direct_check(E):
    endpoints = [set(e) for e in E]
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(15), 2)
             if endpoints[i] & endpoints[j]]
    hist = Counter()
    repaired = set()
    for I in combinations(range(15), 7):
        S = sum(1 << i for i in I)
        inside = [p for p in pairs if p & S == p]
        hist[len(inside)] += 1
        if len(inside) == 2:
            repaired.update(inside)
    return hist, repaired

benchmark = comb(4, 2) + 4 * 11 + 11 // 2
threshold = comb(15, 2) - benchmark + 1
print("host benchmark:", benchmark, "minimum incident pairs:", threshold, flush=True)

for n in (16, 15):
    seen = set()
    counts = Counter()
    by_nu = Counter()
    best_by_nu = {}
    best = None
    for T in nx.nonisomorphic_trees(n):
        counts["input trees"] += 1
        deg = dict(T.degree())
        base = sum(comb(d, 2) for d in deg.values())
        if n == 16:
            candidates = [(None, None, base)] if base >= threshold else []
        else:
            if base + sum(sorted(deg.values())[-2:]) < threshold:
                continue
            candidates = [(u, v, base + deg[u] + deg[v])
                          for u, v in combinations(range(n), 2)
                          if base + deg[u] + deg[v] >= threshold and v not in T[u]]
        for u, v, missing in candidates:
            counts["in-budget generations"] += 1
            if u is not None:
                key = cycle_key(T, u, v)
                if key in seen:
                    continue
                seen.add(key)
            E = list(T.edges())
            if u is not None:
                E.append((u, v))
            E = tuple(sorted(tuple(sorted(e)) for e in E))
            kind, nu, repairs = classify(n, E)
            counts["in-budget distinct"] += 1
            counts[kind] += 1
            if repairs is None:
                continue
            r = len(repairs)
            by_nu[nu] += 1
            best_by_nu[nu] = max(best_by_nu.get(nu, 0), r)
            if best is None or (missing - r, -r, E) < best[0]:
                best = ((missing - r, -r, E), E, missing, repairs)
            if r == missing:
                h, covered = direct_check(E)
                assert h[0] == h[1] == 0 and covered == set(repairs)
                counts["saturated"] += 1
                print("COUNTEREXAMPLE: base edges in ID order:", E,
                      "host edges:", 105 - missing,
                      "repair IDs:", {ids(w): ids(s) for w, s in repairs.items()},
                      flush=True)
    print("base order:", n, "counts:", dict(counts),
          "saturated:", counts["saturated"], flush=True)
    print("copy-free by matching number:", sorted(by_nu.items()),
          "maximum repairs by matching number:", sorted(best_by_nu.items()))
    if best:
        _, E, missing, repairs = best
        h, covered = direct_check(E)
        assert h[0] == h[1] == 0 and covered == set(repairs)
        print("fewest failed additions:", missing - len(repairs),
              "repaired / missing:", (len(repairs), missing),
              "base edges in ID order:", E,
              "seven-sets with 0, 1, 2 incident pairs:", (h[0], h[1], h[2]),
              flush=True)
```
