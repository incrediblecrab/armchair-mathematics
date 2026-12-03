```python
from itertools import combinations, permutations
from collections import Counter

V = tuple(range(15))
ALL = (1 << 15) - 1
PAIRS = tuple(combinations(V, 2))
# Test within-wing repairs before cross-wing repairs; neither is omitted.
REPAIRS = sorted(PAIRS, key=lambda e: 5 <= e[0] < 10 <= e[1])
CROSS = tuple((a, b) for a in range(5, 10) for b in range(10, 15))

def flip(g, e):
    a, b = e
    g[a] ^= 1 << b
    g[b] ^= 1 << a

def graph(edges):
    g = [0] * 15
    for e in edges:
        flip(g, e)
    return g

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def witness(g):
    # A universal vertex can replace a center. If already on the path,
    # swap it with a center. Thus we may fix up to four such centers.
    fixed = tuple(i for i in V if g[i] == (ALL ^ (1 << i)))[:4]
    rest = ALL ^ sum(1 << i for i in fixed)
    eligible = [i for i in vertices(rest) if g[i].bit_count() >= 9]

    def extend(v, unused, length):
        if length == 6:
            return (v,)
        for w in vertices(g[v] & unused):
            p = extend(w, unused ^ (1 << w), length + 1)
            if p is not None:
                return (v,) + p
        return None

    for q in combinations(eligible, 4 - len(fixed)):
        common = rest
        for v in q:
            if not (common >> v) & 1:
                break
            common &= g[v]
        else:
            if common.bit_count() >= 6:
                for v in vertices(common):
                    p = extend(v, common ^ (1 << v), 1)
                    if p is not None:
                        return fixed + q, p
    return None

def inspect(g):
    if witness(g) is not None:
        return "already_contains_target", None
    cert = {}
    for e in REPAIRS:
        a, b = e
        if not (g[a] >> b) & 1:
            flip(g, e)
            w = witness(g)
            flip(g, e)
            if w is None:
                return "target_free_failed_repair", e
            cert[e] = w
    return "saturated", cert

control = {e for e in PAIRS if e[0] < 4}
control.update([(4, 5), (4, 6), (4, 7), (5, 8), (5, 9), (6, 10),
                (6, 11), (7, 12), (7, 13), (7, 14)])
status, cert = inspect(graph(control))
assert (len(control), status, len(cert)) == (60, "saturated", 45)
print("60-edge control: target-free, 45/45 repairs", flush=True)

# Shared vertices U = 0..4. Each path is encoded by its U labels and X's
# for its private vertices. Private vertices can be labeled in path order;
# all remaining vertices of its ten-vertex support are centers.
X = 5
def norm(*paths):
    d = {}
    return tuple(tuple(X if v == X else d.setdefault(v, len(d)) for v in p)
                 for p in paths)

def key(p, q):
    return min(norm(a, b) for h, j in ((p, q), (q, p))
               for a in (h, h[::-1]) for b in (j, j[::-1]))

def uchords(p):
    return frozenset(tuple(sorted((p[i], p[j])))
                     for i in range(6) for j in range(i + 2, 6)
                     if p[i] != X and p[j] != X)

halves = {}
for r in range(1, 6):
    for slots in combinations(range(6), r):
        if sum(j - i > 1 for i, j in combinations(slots, 2)) > 1:
            continue
        for labels in permutations(range(5), r):
            p = [X] * 6
            for i, v in zip(slots, labels):
                p[i] = v
            p = min(tuple(p), tuple(reversed(p)))
            halves[p] = uchords(p)

firsts = {min(norm(p)[0], norm(p[::-1])[0]) for p in halves}
placements = {key(p, q) for p in firsts for q, d in halves.items()
              if len(uchords(p) | d) <= 1}

def target_edges(p, start):
    private = iter(range(start, start + 5))
    path = tuple(next(private) if v == X else v for v in p)
    support = (*range(5), *range(start, start + 5))
    chords = {tuple(sorted((path[i], path[j])))
              for i in range(6) for j in range(i + 2, 6)}
    return set(combinations(support, 2)) - chords

def cross_possible(g):
    # Every edge of the target lies in a K6. A missing cross edge with
    # fewer than four common neighbors cannot create a target using it.
    return all((g[a] >> b) & 1 or (g[a] & g[b]).bit_count() >= 4
               for a, b in CROSS)

by_M = Counter()
by_cost = {58: Counter(), 59: Counter()}
surviving_shapes = set()
first_hit = None

for p, q in sorted(placements):
    h1, h2 = target_edges(p, 5), target_edges(q, 10)
    base = h1 | h2
    M = set(PAIRS) - base
    assert len(h1) == len(h2) == 35
    assert len(M) == 45 - len(uchords(p) | uchords(q))
    by_M[len(M)] += 1
    marks1, marks2 = sorted(h1 - h2), sorted(h2 - h1)
    g = graph(base)
    # g initially includes both marked edges. Besides base, the host
    # can have at most one extra edge z, and only when |M| = 45.
    for z in [None] + (sorted(M) if len(M) == 45 else []):
        if z is not None:
            flip(g, z)
        cost = len(base) + (z is not None) - 2
        c = by_cost[cost]
        c["templates"] += 1
        c["marked_recipes"] += len(marks1) * len(marks2)
        if cross_possible(g):
            surviving_shapes.add((p, q))
            c["templates_passing_cross_before_marks"] += 1
            for e in marks1:
                flip(g, e)
                if cross_possible(g):
                    for f in marks2:
                        flip(g, f)
                        if cross_possible(g):
                            c["recipes_passing_cross_after_marks"] += 1
                            status, cert = inspect(g)
                            c[status] += 1
                            if status == "saturated" and first_hit is None:
                                edges = [ab for ab in PAIRS
                                         if (g[ab[0]] >> ab[1]) & 1]
                                assert len(edges) == cost
                                first_hit = (edges, e, f, p, q, cert)
                        flip(g, f)
                flip(g, e)
        if z is not None:
            flip(g, z)

print("Budget-admissible witness-pair orbits by |M|:", sorted(by_M.items()))
print("Witness-pair orbits passing the pre-mark cross filter:",
      len(surviving_shapes))
print("Their path encodings (5 denotes a private slot):",
      sorted(surviving_shapes))
for cost, c in by_cost.items():
    assert c["recipes_passing_cross_after_marks"] == sum(
        c[k] for k in ("already_contains_target", "target_free_failed_repair",
                       "saturated"))
    print("Host edges:", cost, dict(sorted(c.items())),
          "saturated:", c["saturated"])
print("First counterexample (host edges, marks, path encodings, repair witnesses):",
      first_hit)
```
