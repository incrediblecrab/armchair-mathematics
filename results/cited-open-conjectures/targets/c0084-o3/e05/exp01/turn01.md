```python
from collections import Counter, deque
from functools import cache
from itertools import product

# Dihedral syllables act on Z/6 by i -> k + s*i; a(i)=-i, b(i)=1-i.
def step(g, letter):
    k, s = g
    return ((k + (s if letter == "b" else 0)) % 6, -s)

identity = (0, 1)
word = {identity: ""}
queue = deque([identity])
while queue:
    g = queue.popleft()
    for letter in "ab":
        h = step(g, letter)
        if h not in word:
            word[h] = word[g] + letter
            queue.append(h)
assert len(word) == 12 and max(map(len, word.values())) == 6
dihedral = {(v, t): word[step(g, t)] for g, v in word.items() for t in "ab"}

@cache
def append(v, t):
    if t == "c":
        return v[:-1] if v.endswith("c") else v + "c"
    prefix, sep, last = v.rpartition("c")
    return prefix + sep + dihedral[last, t]

@cache
def normal(v):
    return append(normal(v[:-1]), v[-1]) if v else ""

@cache
def down(v):
    ends = tuple(normal(v[:i] + v[i+1:]) for i in range(len(v)))
    assert len(set(ends)) == len(v) and all(len(u) < len(v) for u in ends)
    return ends

def interval(w):
    vertices = {""}
    for t in w:
        vertices |= {append(v, t) for v in vertices}
    return vertices

flanks = {a + "c" + b: (a, b) for a, b in product(word.values(), repeat=2)}
both_above, one_up = {}, {}
for x, (a, b) in flanks.items():
    both_above[x], one_up[x] = set(), set()
    for z, (p, r) in flanks.items():
        da, db = len(p) - len(a), len(r) - len(b)
        if da > 0 and db > 0:
            both_above[x].add(z)
        if (a == p and db > 0 and db % 2) or (b == r and da > 0 and da % 2):
            one_up[x].add(z)

size = Counter()
by_length = Counter()
base_hist, triple_hist = Counter(), Counter()
best_key = best = other_failure = None

def certificate(w, x, z, V, up, degree):
    return {"w": w, "x": x or "e", "z": z, "length_w": len(w),
            "interval_size": len(V), "degree_x": degree[x], "degree_z": degree[z],
            "upward_star_(word,degree)": sorted(((y, degree[y]) for y in up[x]),
                                                 key=lambda p: (len(p[0]), p[0]))}

for blocks in product(("ab", "ba", "aba", "bab"), repeat=4):
    w = "c".join(blocks)
    assert normal(w) == w
    V = interval(w)
    up = {v: [] for v in V}
    for y in V:
        for x in down(y):
            up[x].append(y)
    degree = {x: len(x) + len(ys) for x, ys in up.items()}
    assert min(degree.values()) >= len(w) and degree[w] == len(w)
    positive = {x for x in V if degree[x] > len(w)}
    one = V.intersection(flanks)
    zero_one = one - positive
    size["tops"] += 1
    size["interval_vertices_with_multiplicity"] += len(V)
    size["one_c_vertices"] += len(one)
    size["zero_one_c_vertices"] += len(zero_one)
    by_length[len(w)] += 1
    hits = 0

    for x in one:
        assert {y for y in up[x] if y in flanks} == one_up[x] & V
    for x in zero_one:
        assert len(up[x]) == len(w) - len(x)
        strict = both_above[x] & V
        zs = strict & positive
        size["two_flank_pairs_from_zero_before_positive_filter"] += len(strict)
        if not zs:
            continue
        assert zs.isdisjoint(up[x])
        k = sum(y in positive for y in up[x])
        base_hist[k] += 1
        triple_hist[k] += len(zs)
        hits += len(zs)
        z = min(zs, key=lambda v: (len(v), v))
        key = (k, len(w), len(x), len(z), w, x, z)
        if best_key is None or key < best_key:
            best_key = key
            best = certificate(w, x, z, V, up, degree)
    size["tops_with_two_flank_hit"] += int(hits > 0)

    # Within these same intervals, check whether any zero star misses
    # positivity at all, by propagating a positive endpoint down the graph.
    reach = {}
    for x in sorted(V, key=len, reverse=True):
        if x in positive:
            reach[x] = x
            continue
        z = min((reach[y] for y in up[x] if y in reach),
                key=lambda v: (len(v), v), default=None)
        if z is None:
            continue
        reach[x] = z
        size["zero_bases_with_positive_above"] += 1
        size["zero_one_c_bases_with_positive_above"] += int(x in one)
        if positive.isdisjoint(up[x]):
            size["zero_stars_missing_positive_above"] += 1
            if other_failure is None:
                other_failure = certificate(w, x, z, V, up, degree)

assert size["tops"] == 256
print("tops by length:", sorted(by_length.items()))
print("counts:", dict(sorted(size.items())))
print("positive upward neighbors -> number of qualifying (w,x):", sorted(base_hist.items()))
print("positive upward neighbors -> number of qualifying (w,x,z):", sorted(triple_hist.items()))
print("minimum:", min(base_hist, default=None), "attaining example:", best)
print("lookup failures anywhere in the 256 intervals:",
      size["zero_stars_missing_positive_above"], "first:", other_failure)
```
