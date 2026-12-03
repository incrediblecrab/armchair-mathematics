```python
from collections import Counter, defaultdict
from itertools import combinations, product

X, Y, z = tuple(range(5)), tuple(range(5, 10)), 10
path = (5, 0, 6, 1, z, 2, 7, z, 8, 3, 9, 4)
H = tuple((a, b) if i % 2 == 0 else (b, a)
          for i, (a, b) in enumerate(zip(path, path[1:])))
HR = tuple((v, u) for u, v in H)
V = (1 << 11) - 1
FULL = (1 << len(H)) - 1
assert len(set(H)) == 11 and all(u != v for u, v in H)

def half(side, heavy):
    src = side + (z,)
    # Each column chooses predecessors from src. Base-8 digits count
    # selections at each source without carries (only five columns).
    place = tuple(1 << (3*i) for i in range(6))
    need = [4 - sum(u == a for u, v in heavy) for a in src]
    assert sum(need) == 13
    margin = sum(d*p for d, p in zip(need, place))
    templates = []
    for t in range(1, 64):
        shore = {a for i, a in enumerate(src) if t >> i & 1}
        crossing = [(j, v) for j, (u, v) in enumerate(heavy)
                    if u in shore and v not in shore]
        multiplicity = Counter(v for j, v in crossing)
        eligible = sum(1 << j for j, v in crossing if multiplicity[v] == 1)
        # All unknown heads belong to side; all heavy heads lie outside
        # side, so their contributions to the boundary are disjoint.
        outside = tuple(i for i, a in enumerate(side) if a not in shore)
        missing = 3 - len(multiplicity)
        if eligible and 0 <= missing <= len(outside):
            selected = sum(place[i] for i in range(6) if t >> i & 1)
            templates.append((selected, outside, missing, eligible))

    cache = {}
    support = 0
    for matched in combinations(side, 2):
        groups = defaultdict(list)
        options = [tuple(sum(place[i] for i in pred)
                         for pred in combinations([i for i in range(6) if src[i] != a],
                                                  3 - int(a in matched)))
                   for a in side]
        assert all(len(col) == 10 for col in options)
        for cols in product(*options):
            if sum(cols) != margin:
                continue
            mask = 0
            for selected, outside, missing, eligible in templates:
                if sum(bool(cols[i] & selected) for i in outside) == missing:
                    mask |= eligible
            groups[mask].append(cols)
            support |= mask
        cache[matched] = groups
    print("side", side, "degree-feasible halves by matched pair",
          [(p, sum(map(len, g.values()))) for p, g in cache.items()])
    print("side mask-size histogram",
          dict(sorted(sum((Counter({}) for _ in ()), Counter()).items()))
          if not cache else
          dict(sorted((s, sum(len(cs) for g in cache.values() for m, cs in g.items()
                              if m.bit_count() == s))
                      for s in sorted({m.bit_count() for g in cache.values() for m in g}))))
    print("heavy edges never witnessed on this side (1-based)",
          [j+1 for j in range(11) if not support >> j & 1])
    return cache

print("H in bit order:", H)
left, right = half(X, HR), half(Y, H)
hist, matching_best, jobs = Counter(), Counter(), []
for (xs, gx), (ys, gy) in product(left.items(), right.items()):
    best = -1
    for (mx, cx), (my, cy) in product(gx.items(), gy.items()):
        size = (mx | my).bit_count()
        hist[size] += 2 * len(cx) * len(cy)
        best = max(best, size)
        if size == 11:
            jobs.append((xs, ys, cx, cy))
    matching_best[best] += 2
assert sum(matching_best.values()) == 200
print("degree-compatible labeled completions by union size:", dict(sorted(hist.items())))
print("forward matchings by maximum union size:", dict(sorted(matching_best.items())))
print("full-cover completions:", hist[11])

def make_rows(xs, ys, cx, cy):
    arcs = set(H) | set(zip(xs, ys))
    for side, cols, reverse in ((X, cx, True), (Y, cy, False)):
        for a, col in zip(side, cols):
            for i, b in enumerate(side + (z,)):
                if col & (1 << (3*i)):
                    arcs.add((a, b) if reverse else (b, a))
    assert len(arcs) == 39 and all(u != v for u, v in arcs)
    return [sum(1 << v for u, v in arcs if u == a) for a in range(11)]

def vertices(mask):
    return [a for a in range(11) if mask >> a & 1]

def reach(rows, root, keep):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & keep & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

deletions = [sum(1 << a for a in s) for d in range(3)
             for s in combinations(range(11), d)]
assert len(deletions) == 67

def certify(rows):
    rev = [sum(1 << u for u in range(11) if rows[u] >> v & 1) for v in range(11)]
    degrees = [(rev[a].bit_count(), rows[a].bit_count()) for a in range(11)]
    assert degrees == [(4, 3)]*5 + [(3, 4)]*5 + [(4, 4)]
    for s in deletions:
        keep = V ^ s
        root = (keep & -keep).bit_length()-1
        if reach(rows, root, keep) != keep or reach(rev, root, keep) != keep:
            return False
    print("COUNTEREXAMPLE rows (bit v denotes head v):", rows)
    print("(indegree,outdegree):", degrees, "; all 67 deletion tests passed")
    for u in range(11):
        for v in vertices(rows[u]):
            minus = rows.copy()
            minus[u] ^= 1 << v
            for s in deletions:
                if s.bit_count() != 2 or s & ((1 << u) | (1 << v)):
                    continue
                p = reach(minus, u, V ^ s)
                q = V ^ (s | p)
                if q >> v & 1:
                    assert [(a, b) for a in vertices(p) for b in vertices(q & rows[a])] == [(u, v)]
                    print((u, v), "P,S,Q:", vertices(p), vertices(s), vertices(q))
                    break
            else:
                raise AssertionError(("missing private cut", u, v))
    return True

def check_full_pairs():
    checked = 0
    for xs, ys, cx, cy in jobs:
        for paired_ys in (ys, ys[::-1]):
            for a, b in product(cx, cy):
                checked += 1
                if certify(make_rows(xs, paired_ys, a, b)):
                    return
    assert checked == hist[11]
    print("Full-cover completions tested:", checked, "; strong counterexamples: 0")

check_full_pairs()
```
