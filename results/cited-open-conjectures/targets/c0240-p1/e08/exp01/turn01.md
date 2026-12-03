```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx

TARGET = 1025

def test(n, D, label):
    assert len(D) == 10
    full = (1 << n) - 1
    blocks = [sum(1 << ((x + t) % n) for x in D) for t in range(n)]
    placement = {}
    for t, b in enumerate(blocks):
        h = b
        while True:
            placement[h] = placement.get(h, 0) | (1 << t)
            if not h:
                break
            h = (h - 1) & b

    w = Counter(placement.values())
    assert all(sum(v for p, v in w.items() if p & (1 << t)) == 1024
               for t in range(n))
    print(label, "n", n, "D", sorted(D), "holes", len(placement),
          "distinct masks", len(w), flush=True)

    # Every clique has a minimum-cardinality mask. Translate it to one
    # representative; never use rotations to identify different instances.
    unseen = set(w)
    stats = defaultdict(list)
    optimum, witness = 1024, None
    while unseen:
        a = min(unseen)
        orbit = {((a << t) & full) | (a >> (n - t)) for t in range(n)}
        assert all(w[p] == w[a] for p in orbit)
        unseen.difference_update(orbit)
        k = a.bit_count()
        pool = [p for p in w if p & a and p.bit_count() >= k]
        raw = total = sum(w[p] for p in pool)
        discarded_bound = rounds = 0

        # A clique containing p weighs at most the weight of its closed
        # neighborhood. Bound it at the first round that removes a member.
        while total >= TARGET:
            degree = {p: sum(w[q] for q in pool if p & q) for p in pool}
            drop = {p for p in pool if degree[p] < TARGET}
            if not drop:
                break
            discarded_bound = max(discarded_bound, max(degree[p] for p in drop))
            total -= sum(w[p] for p in drop)
            pool = [p for p in pool if p not in drop]
            rounds += 1

        solved = int(total >= TARGET)
        if solved:
            g = nx.Graph()
            g.add_nodes_from((p, {"weight": w[p]}) for p in pool)
            g.add_edges_from((p, q) for p, q in combinations(pool, 2) if p & q)
            clique, total = nx.max_weight_clique(g, weight="weight")
            if total > optimum:
                optimum, witness = total, sorted(clique)
        stats[k].append((raw, max(discarded_bound, total), rounds, solved))

    upper = max(row[1] for rows in stats.values() for row in rows)
    assert upper == optimum
    print("k: (anchor orbits, max initial weight, certified upper,"
          " max peel rounds, exact clique solves)")
    print({k: (len(rows), max(r[0] for r in rows), max(r[1] for r in rows),
               max(r[2] for r in rows), sum(r[3] for r in rows))
           for k, rows in sorted(stats.items())})
    print("exact maximum", optimum, "density", f"{optimum}/2^{n}", flush=True)

    if witness is not None:
        chosen = set(witness)
        recounted = Counter()
        for h in placement:
            p = sum(1 << t for t, b in enumerate(blocks) if h & ~b == 0)
            if p in chosen:
                recounted[p] += 1
        assert set(recounted) == chosen and sum(recounted.values()) == optimum
        assert all(p & q for p in witness for q in witness)
        print("WITNESS: take every S whose complement has one of these"
              " decimal placement masks (mask, multiplicity):",
              sorted(recounted.items()), flush=True)

for n, A in [(32, {1, 2, 3, 4}), (48, {1, 8, 9, 17})]:
    for sign in [1, -1]:
        D = {x for x in range(n) if x % (n // 2) in A}
        test(n, D | {0, (sign * (n // 4)) % n}, f"sign={sign:+}")

for e in [0, 1]:
    # CRT identification x -> (x mod 17, x mod 2).
    D = {x for x in range(34)
         if x % 17 in {0, 2, 3, 5} or (x % 17, x % 2) in {(1, 0), (4, e)}}
    test(34, D, f"e={e}")
```
