```python
from collections import Counter
from functools import cache
from itertools import product

# Independent forward audit: generate lattice reading words cell by cell,
# recording the least gap each pair of rows requires. No reverse-search bounds.
Z = (0,) * 8

@cache
def rows(p, width, final_mod):
    out = []
    a = list(p)
    word = []

    def visit(left, largest):
        if final_mod > 1:
            debt = [(-x) % final_mod for x in a]
            if sum(debt) > left or any(debt[largest + 1:]):
                return
        if not left:
            out.append((tuple(reversed(word)), tuple(a)))
            return
        for x in range(largest + 1):
            if x and a[x] == a[x - 1]:
                continue
            a[x] += 1
            word.append(x)
            visit(left - 1, x)
            word.pop()
            a[x] -= 1

    visit(width, 7)
    return tuple(out)

@cache
def least_gap(upper, lower, m):
    for g in range(max(0, (len(lower) - len(upper)) // m), len(lower) // m + 1):
        overlap = len(lower) - m * g
        if all(upper[k] < lower[m * g + k] for k in range(overlap)):
            return g
    raise AssertionError("disjoint rows always work")

def prefixes(m):
    q = Counter({(Z, (), ()): 1})
    prescribed = ((0,) * 6, (0,) * 2 + (1,) * 4,
                  (1,) * 4 + (2,) * 2, (2,) * 6)
    for i in range(4):
        nxt = Counter()
        for (p, u, gaps), n in q.items():
            for v, t in rows(p, 2 * m, 1):
                if m == 3 and v != prescribed[i]:
                    continue
                if i and least_gap(u, v, m) > 1:
                    continue
                nxt[t, v, gaps] += n
        q = nxt
    return q

def contents_by_profile(tail, m, initial):
    q = initial
    bins = Counter()
    for i, width in enumerate(tail):
        nxt = Counter()
        for (p, u, gaps), n in q.items():
            for v, t in rows(p, m * width, m if i == 3 else 1):
                newg = gaps + (least_gap(u, v, m),)
                if i == 3:
                    assert all(x % m == 0 for x in t)
                    bins[tuple(x // m for x in t), newg] += n
                else:
                    nxt[t, v, newg] += n
        q = nxt
    counts = Counter()
    for (mu, min_gaps), n in bins.items():
        for g in product(*(range(low, high + 1) for low, high in zip(min_gaps, tail))):
            counts[mu, g] += n
    return counts

p1, p3 = prefixes(1), prefixes(3)
assert sum(p3.values()) == 1
best = None
best_example = None
shapes = base3 = supported = joint = 0
for tail in product((1, 2), repeat=4):
    b = contents_by_profile(tail, 1, p1)
    s = contents_by_profile(tail, 3, p3)
    shapes += sum(1 for _ in product(*(
        range(max(0, v-u), v+1) for u, v in zip((2,) + tail[:-1], tail)
    )))
    base3 += sum(x == 3 for x in b.values())
    supported += len(s)
    joint += sum(b[key] <= 3 for key in s)
    local_b, key = min((b[key], key) for key in s)
    if best is None or local_b < best:
        best = local_b
        best_example = (tail, key, s[key])
    print("tail", tail, "planted shape/content pairs", len(s),
          "minimum exact base coefficient", local_b, flush=True)
print("profiles", shapes, "base-three pairs (including collinear)", base3,
      "planted pairs", supported, "planted pairs with base <= 3", joint)
print("sharp minimum", best, "at (tail, (mu, tail_gaps), planted_count)", best_example)
```
