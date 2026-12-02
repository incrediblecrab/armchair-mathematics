```python
from collections import Counter
from functools import cache
from itertools import product

letters = "abcd"
E = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
mat = [E]                       # Four columns: images of the simple roots
ids = {E: 0}

@cache
def step(x, i):
    A = mat[x]
    u = A[i]
    B = tuple(
        tuple(-k for k in u) if j == i else
        A[j] if {i, j} == {2, 3} else
        tuple(p + q for p, q in zip(A[j], u))
        for j in range(4)
    )
    if B not in ids:
        ids[B] = len(mat)
        mat.append(B)
    return ids[B]

@cache
def desc(x):
    return sum(1 << i for i, col in enumerate(mat[x]) if sum(col) < 0)

@cache
def red(x):
    if x == 0:
        return ()
    i = next(i for i in range(4) if desc(x) & (1 << i))
    return red(step(x, i)) + (i,)

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else 0

def name(x):
    return "".join(letters[i] for i in red(x)) or "e"

def length(x):
    return len(red(x))

def maximum(x):
    for i in (2, 3):
        if not desc(x) & (1 << i):
            x = step(x, i)
    assert desc(x) & 12 == 12
    return x

@cache
def down(z):
    r = red(z)
    D = tuple(value(r[:i] + r[i+1:]) for i in range(len(r)))
    assert len(set(D)) == len(r) and all(length(x) < len(r) for x in D)
    return D

def graph(w):
    V = {0}
    for i in red(w):
        V |= {step(x, i) for x in V}
    up = {x: [] for x in V}
    for z in V:
        for x in down(z):
            up[x].append(z)
    deg = {x: length(x) + len(up[x]) for x in V}
    L = length(w)
    assert deg[w] == L and min(deg.values()) == L
    assert all(deg[step(x, i)] == deg[x] for x in V for i in (2, 3))
    # A witness anywhere above, found independently of the neighbor test.
    wit = {}
    for x in sorted(V, key=length, reverse=True):
        if deg[x] > L:
            wit[x] = x
        else:
            wit[x] = next((wit[z] for z in up[x]
                           if length(z) == length(x) + 1 and wit[z] is not None), None)
    return up, deg, wit

def positions(x, z):
    # Find a reduced subword for x in the displayed reduced word for z.
    r = red(z)
    cur, used = x, []
    for k in range(len(r) - 1, -1, -1):
        if desc(cur) & (1 << r[k]):
            cur = step(cur, r[k])
            used.append(k + 1)
    assert cur == 0 and len(used) == length(x)
    return used[::-1]

blocks = ("abc", "bac", "abd", "bad")
tops = {}
inputs = Counter()
for k in (3, 4):
    for parts in product(blocks, repeat=k):
        v = "".join(parts)
        if not ("c" in v and "d" in v):
            continue
        w = maximum(value(tuple(letters.index(s) for s in v)))
        inputs[k] += 1
        tops.setdefault(w, []).append(parts)

stats, profiles, by_length = Counter(), Counter(), {}
best = fallback = None
for w in sorted(tops, key=lambda z: (length(z), name(z))):
    L = length(w)
    up, deg, wit = graph(w)
    row = by_length.setdefault(L, Counter())
    row["tops"] += 1
    row["vertices"] += len(up)
    row["edges"] += sum(map(len, up.values()))
    row["positive_tops"] += max(deg.values()) > L
    stats["largest_defect"] = max(stats["largest_defect"], max(deg.values()) - L)
    for x in up:
        if desc(x) & 12 != 12:
            continue
        row["maximal_pairs"] += 1
        if deg[x] > L:
            row["already_positive"] += 1
            if fallback is None:
                fallback = (w, x)
            continue
        row["zero"] += 1
        if wit[x] is None:
            continue
        row["zero_positive_above"] += 1
        pos = [z for z in up[x] if deg[z] > L]
        p = tuple(sum(((desc(z) >> 2) & 3) == j for z in pos) for j in range(4))
        profiles[p] += 1
        split = bool(p[1] and p[2])
        row["with_ineligible_positive"] += sum(p[:3]) > 0
        row["both_singleton_classes"] += split
        row["no_eligible_positive"] += not p[3]
        row["distinctive_hit"] += split and not p[3]
        row["no_eligible_positive_cover"] += not any(
            length(z) == length(x) + 1 and desc(z) & 12 == 12 for z in pos)
        simple = {value((i,) + red(x)) for i in range(4)}
        row["no_simple_left_positive"] += simple.isdisjoint(pos)
        score = (bool(p[3]), not split, not sum(p[:3]), p[3], L, length(x), name(w), name(x))
        if best is None or score < best[0]:
            best = (score, w, x)

print("raw block sequences by block count:", dict(inputs), "distinct tops:", len(tops))
for L, row in sorted(by_length.items()):
    print("length", L, dict(row))
totals = sum(by_length.values(), Counter())
print("totals", dict(totals), "largest defect", stats["largest_defect"])
print("positive neighbor profile (neither,c-only,d-only,both): number of zero/positive-above pairs")
for p, n in sorted(profiles.items()):
    print(p, n)

if best is not None or fallback is not None:
    w, x = best[1:] if best is not None else fallback
    up, deg, wit = graph(w)
    L = length(w)
    eligible_pos = [z for z in up[x] if desc(z) & 12 == 12 and deg[z] > L]
    y = (min(eligible_pos, key=lambda z: (length(z), name(z)))
         if eligible_pos else maximum(wit[x]))
    print("selected example; input blocks:", tops[w][0],
          "|I_w|", len(up), "edge count", sum(map(len, up.values())))
    for role, z in (("x", x), ("w", w), ("positive witness", y)):
        print(role, name(z), "length", length(z), "down", length(z), "up", len(up[z]),
              "full degree", deg[z], "defect", deg[z] - L)
    print("subword positions (1-based): x in witness", positions(x, y),
          "witness in w", positions(y, w))
    print("ALL upward neighbors of x: word, J-descents, full degree, position deleted to get x")
    for z in sorted(up[x], key=lambda z: (length(z), name(z))):
        print(name(z), "".join(letters[i] for i in (2, 3) if desc(z) & (1 << i)) or "-",
              deg[z], down(z).index(x) + 1)
```
