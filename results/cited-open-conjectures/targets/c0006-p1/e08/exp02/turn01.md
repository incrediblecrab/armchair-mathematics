```python
from collections import Counter
from itertools import combinations
from random import Random

# Codes 0..4 are ordinary vertices, 5..9 are marks, and 10 is the apex.
def red(x, y):
    if 10 in (x, y):
        return 5 <= min(x, y) < 10
    return not (x >= 5 and y >= 5) and (x - y) % 5 in (1, 4)

blue = [[not red(x, y) for y in range(11)] for x in range(11)]

def score(w):
    # For a blue outer edge (i,j), the two orientations extend the best
    # opposite orientation on (h,j) or (i,h), respectively, with i<h<j.
    col = [1] * len(w)
    best = 1
    for i in reversed(range(len(w))):
        row = 1
        b = blue[w[i]]
        for j in range(i + 1, len(w)):
            if b[w[j]]:
                left, right = 1 + col[j], 1 + row
                if left > row:
                    row = left
                if right > col[j]:
                    col[j] = right
        best = max(best, row)
    return best

def rotate(w, r):
    return w[r:] + w[:r]

def traversal(vertices):
    return [vertices[t // 2 if t % 2 == 0 else -1 - t // 2]
            for t in range(len(vertices))]

def valid(w, path):
    return (len(set(path)) == len(path) and path == traversal(sorted(path))
            and all(blue[w[i]][w[j]] for i, j in zip(path, path[1:])))

a, b = [0, 2] * 8 + [0], [1, 3] * 8 + [1]
bases = []
suffix_counts = Counter()
for r in range(17):
    for s in range(17):
        w = rotate(a, r) + [4] * 8 + rotate(b, s)
        m = score(w)
        bases.append((m, r, s, w))
        suffix_counts[sum(valid(w, traversal([i] + list(range(25, 42))))
                          for i in range(25))] += 1

hist = Counter(m for m, r, s, w in bases)
lower = min(hist)
pool = [(r, s, w) for m, r, s, w in bases if m == lower]
print("42-vertex longest AP histogram:", sorted(hist.items()))
print("Survivors:", sum(v for m, v in hist.items() if m < 18))
print("First minimizer (left rotations, word):", pool[0][:2],
      ''.join(map(str, pool[0][2])))
print("AP18s using the full suffix (count, number of words):", sorted(suffix_counts.items()))

# Every completion scores at least 'lower'. Try to attain it, which would
# certify the exact 43-vertex minimum without enumerating every completion.
rng = Random(4318)
best = 44
for attempt in range(1, 40001):
    r, s, base = rng.choice(pool)
    w = base.copy()
    marks = [rng.choice([i for i, x in enumerate(w) if x == t]) for t in range(5)]
    for i in marks:
        w[i] += 5
    gap = rng.randrange(43)
    w.insert(gap, 10)
    m = score(w)
    if m < best:
        best = m
        record = (r, s, [i + 1 for i in marks], gap, w)
        if best == lower:
            break

r, s, marks, gap, w = record
print("43-vertex bounds:", lower, best, "completions scored:", attempt)
print("Best completion: rotations", (r, s), "marks by type (1-based before insertion)",
      marks, "original vertices preceding apex", gap)

# Independently store actual traversals, explicitly trying every inner endpoint.
left, right = {}, {}
longest = []
for d in range(1, len(w)):
    for i in range(len(w) - d):
        j = i + d
        if red(w[i], w[j]):
            continue
        left[i, j] = [i] + max(([j], *(right[h, j] for h in range(i + 1, j)
                                        if (h, j) in right)), key=len)
        right[i, j] = [j] + max(([i], *(left[i, h] for h in range(i + 1, j)
                                        if (i, h) in left)), key=len)
        if len(left[i, j]) > len(longest):
            longest = left[i, j]
assert len(longest) == best and valid(w, longest)
print("Longest blue traversal (1-based after insertion):", [i + 1 for i in longest])
print("Red edges:", sum(red(x, y) for x, y in combinations(w, 2)),
      "red triangles:", sum(red(x, y) and red(y, z) and red(z, x)
                            for x, y, z in combinations(w, 3)))
```
