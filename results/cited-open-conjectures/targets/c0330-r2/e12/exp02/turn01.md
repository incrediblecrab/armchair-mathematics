```python
from itertools import combinations, product
from collections import Counter

V = range(18)
C = frozenset(range(4))
# p1,...,p7 are 4,...,10; chain tips are 13 and 17.
seed_edges = [(u, v) for u, v in combinations(range(11), 2)
              if u < 4 or v == u + 1]
assert len(seed_edges) == 40

def link(a, u, v):
    a[u].add(v)
    a[v].add(u)

def unlink(a, u, v):
    a[u].remove(v)
    a[v].remove(u)

def chains(start, length):
    histories = [(frozenset(q),) for q in combinations(sorted(C | {6, 7}), 5)]
    for i in range(1, length):
        histories = [h + (frozenset(q) | {start + i - 1},)
                     for h in histories for q in combinations(sorted(h[-1]), 4)]
    return histories

def clique(a, q):
    return all(v in a[u] for u, v in combinations(q, 2))

def has_k4(a, vertices):
    return any(clique(a, q) for q in combinations(vertices, 4))

def longest_path(a, vertices):
    best = ()
    def grow(path, unused):
        nonlocal best
        if len(path) > len(best):
            best = path
        for v in a[path[-1]] & unused:
            grow(path + (v,), unused - {v})
    for v in vertices:
        grow((v,), vertices - {v})
    return best

def witness(a):
    for q in combinations([v for v in V if len(a[v]) >= 10], 4):
        if clique(a, q):
            path = longest_path(a, set.intersection(*(a[v] for v in q)))
            if len(path) >= 7:
                return q, path[:7]
    return None

seed = [set() for _ in V]
for u, v in seed_edges:
    link(seed, u, v)
assert witness(seed) is not None
left, right = chains(11, 3), chains(14, 4)
assert (len(left), len(right)) == (150, 750)

counts = Counter()
orders = {}
for f in seed_edges:
    base = [s.copy() for s in seed]
    unlink(base, *f)
    counts["histories"] += len(left) * len(right)

    # No attachment sees p1, and neither tip receives a later neighbor.
    # Thus its birth neighbors intersected with N(p1) give the EXACT
    # common neighborhood, independent of the other chain.
    def eligible(h):
        return has_k4(base, h[-1] & base[4])
    L, R = [h for h in left if eligible(h)], [h for h in right if eligible(h)]
    for l, r in product(L, R):
        counts["both tip-p1 pairs have common K4"] += 1
        a = [s.copy() for s in base]
        for start, h in ((11, l), (14, r)):
            for x, neighbors in enumerate(h, start):
                for v in neighbors:
                    link(a, x, v)
        missing = [(u, v) for u, v in combinations(V, 2) if v not in a[u]]
        assert len(missing) == 79
        tips = [e for e in missing if 13 in e or 17 in e]
        counts["universal-free after tip-p1 filter"] += int(max(map(len, a)) < 17)
        if not all(has_k4(a, a[u] & a[v]) for u, v in tips):
            continue
        counts["all tip pairs have common K4"] += 1
        if all(len(a[c]) == 17 for c in C):
            counts["seed K4 universal after all-tip filter"] += 1
            i, = l[0] - C
            j, = r[0] - C
            orders[i - 3, j - 3, f[0] - 3, f[1] - 3] = len(longest_path(a, set(V) - C))
        if witness(a) is not None:
            counts["already contains target after all-tip filter"] += 1
            continue
        counts["target-free after all-tip filter"] += 1
        repairs = {}
        for u, v in tips + [e for e in missing if e not in tips]:
            link(a, u, v)
            w = witness(a)
            unlink(a, u, v)
            if w is None:
                break
            repairs[u, v] = w
            if len(repairs) == len(tips):
                counts["target-free repairing all tips"] += 1
                counts["also universal-free"] += int(max(map(len, a)) < 17)
        if len(repairs) == 79:
            print("COUNTEREXAMPLE:", l, r, f, repairs)
            counts["saturated"] += 1

for key in ("histories", "both tip-p1 pairs have common K4",
            "universal-free after tip-p1 filter", "all tip pairs have common K4",
            "seed K4 universal after all-tip filter", "already contains target after all-tip filter",
            "target-free after all-tip filter", "target-free repairing all tips",
            "also universal-free", "saturated"):
    print(key, counts[key])
print("Longest path orders outside C: rows = attachment roots; columns = deleted p_i p_(i+1)")
for i, j in product((3, 4), repeat=2):
    print((i, j), [orders.get((i, j, t, t + 1)) for t in range(1, 7)])
```
