```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import numpy as np

E = (1, 2, 3, 4, 5, 6)
x = (7, 4, 3, -1, 8, 0)
base = (14, 7, 3, -2, -1, 0)

@cache
def length(v):
    return sum(abs((v[j] - v[i]) // 6) for i in range(6) for j in range(i + 1, 6))

def left(v, a, b):
    return tuple(k + (b-a) if (k-a) % 6 == 0 else
                 k - (b-a) if (k-b) % 6 == 0 else k for k in v)

def maximal(v):
    return v[0] > v[1] > v[2]

def right(v, i):
    if i == 0:
        return (v[-1]-6,) + v[1:-1] + (v[0]+6,)
    return v[:i-1] + (v[i], v[i-1]) + v[i+1:]

def descent(v, i):
    return v[-1] > v[0]+6 if i == 0 else v[i-1] > v[i]

@cache
def stripping_word(w):
    v, word = w, []
    while v != E:
        i = next(i for i in range(6) if descent(v, i))
        word.append(i)
        v = right(v, i)
    assert len(word) == length(w)
    return tuple(word)

def subword_le(v, w):
    for i in stripping_word(w):
        if descent(v, i):
            v = right(v, i)
    return v == E

def rank_le(vertices, w):
    # At p=0 the six strands end at v(r)-6. Advancing p adds just v(p).
    A = np.array([*vertices, w], dtype=np.int64)
    Q = np.arange(int(A.min())-12, int(A.max())+2)
    R = np.maximum(0, 1 + (A[:, :, None]-6-Q) // 6).sum(axis=1)
    ok = np.ones(len(vertices), dtype=bool)
    for i in range(6):
        R += A[:, i, None] >= Q
        ok &= (R[:-1] <= R[-1]).all(axis=1)
    # Higher thresholds have zero ranks; below the grid lowering q by
    # six adds six to every rank. One full low period was included.
    return ok.tolist()

@cache
def neighbors(v, w):
    labels = [(a, a+k) for a in range(1, 7)
              for k in range(1, length(v)+length(w)+1) if k % 6]
    ends = [left(v, a, b) for a, b in labels]
    keep = [subword_le(y, w) for y in ends]
    assert keep == rank_le(ends, w)
    rows = tuple((t, y) for t, y, yes in zip(labels, ends, keep) if yes)
    assert len({y for _, y in rows}) == len(rows)
    assert sum(length(y) < length(v) for _, y in rows) == length(v)
    return rows

H = {}
for k in range(3):
    for word in product(range(6), repeat=k):
        h = E
        for i in reversed(word):
            a = i or 6
            h = left(h, a, a+1)
        H.setdefault(h, ''.join(map(str, word)) or 'e')

tops = defaultdict(list)
for h, word in H.items():
    u = tuple(h[(k-1) % 6] + 6*((k-1)//6) for k in base)
    w = tuple(sorted(u[:3], reverse=True)) + u[3:]
    tops[w].append(word)

assert maximal(x) and length(x) == 14 and length(base) == 23
print("distinct h by length:", sorted(Counter(map(length, H)).items()))
print("distinct lifted tops:", len(tops))
hist, detectors, candidates = Counter(), Counter(), []
print("h | w | L | d(x) | #up | #eligible | #positive up | #positive eligible")
for w in sorted(tops, key=lambda w: (length(w), w)):
    inside = subword_le(x, w)
    assert [inside] == rank_le([x], w)
    if not inside:
        print('/'.join(tops[w]), w, "x not <= w")
        continue
    L = length(w)
    nx = neighbors(x, w)
    up = [(t, y, length(y), len(neighbors(y, w)), maximal(y))
          for t, y in nx if length(y) > length(x)]
    assert len(nx) >= L and all(d >= L for _, _, _, d, _ in up)
    pos = [row for row in up if row[3] > L]
    eligpos = [row for row in pos if row[4]]
    hist[len(nx)-L] += 1
    print('/'.join(tops[w]), w, L, len(nx), len(up),
          sum(row[4] for row in up), len(pos), len(eligpos))
    if w == base or (len(nx) == L and pos):
        print("  all upward (left label, actual window, length, full degree, maximal):")
        for row in up:
            print(" ", row)
    if len(nx) == L and pos:
        detectors[len(eligpos)] += 1
        if not eligpos:
            candidates.append(w)
            if len(candidates) == 1:
                print("CERTIFICATE: x, one positive witness, then every eligible endpoint; "
                      "each with its complete qualifying left-label list")
                for v in [x, pos[0][1]] + [row[1] for row in up if row[4]]:
                    print(v, [t for t, _ in neighbors(v, w)])

print("retained tops:", sum(hist.values()), "start-defect histogram:", sorted(hist.items()))
print("decisive tops by number of positive actual maximal neighbors:", sorted(detectors.items()))
print("counterexample tops:", candidates)
```
