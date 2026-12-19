```python
from collections import Counter
from functools import reduce
from operator import or_
import numpy as np

LIM = 16
A = ((2, -1, -1), (-2, 2, -2), (-1, -1, 2))
identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

# Columns are the images of the simple roots. Append s on the right.
def append(m, s):
    return tuple(tuple(v - a*u for v, u in zip(col, m[s]))
                 for col, a in zip(m, A[s]))

mat, word, parent = [identity], [()], [-1]
index, step = {identity: 0}, []
for i, m in enumerate(mat):
    row = []
    for s in range(3):
        p = append(m, s)
        j = index.get(p, -1)
        if j < 0 and len(word[i]) < LIM:
            j = index[p] = len(mat)
            mat.append(p)
            word.append(word[i] + (s,))
            parent.append(i)
        row.append(j)
    step.append(row)

n = len(mat)
ell = [len(v) for v in word]
dr = [sum(1 << s for s, j in enumerate(row) if j >= 0 and ell[j] < ell[i])
      for i, row in enumerate(step)]
assert all(dr[i] == sum(1 << s for s, col in enumerate(m) if max(col) <= 0)
           for i, m in enumerate(mat))

# Deletions in u*s: delete inside u and append s, or delete the final s.
# Do not discard products whose deletion word is nonreduced.
down = [[] for _ in range(n)]
up = [[] for _ in range(n)]
ideal = [1] + [0]*(n-1)
padded = np.full((n, LIM), n, dtype=np.intp)
for y in range(1, n):
    u, s = parent[y], word[y][-1]
    row = down[y] = [step[v][s] for v in down[u]] + [u]
    assert len(set(row)) == len(row) == ell[y]
    assert all(v >= 0 and ell[v] < ell[y] for v in row)
    padded[y, :len(row)] = row
    for v in row:
        up[v].append(y)
    ideal[y] = reduce(or_, (ideal[v] for v in row if ell[v]+1 == ell[y]), 1 << y)

def flags(bits):
    return np.unpackbits(np.frombuffer(bits.to_bytes((n+7)//8, "little"),
                                       dtype=np.uint8), bitorder="little")[:n]

def name(v):
    return "".join(map(str, word[v])) or "e"

def desc(v):
    return tuple(s for s in range(3) if dr[v] & (1 << s))

lengths = np.array(ell, dtype=np.intp)
descents = np.array(dr, dtype=np.uint8)
hist, by_size, by_length = Counter(), Counter(), Counter()
tops = common_pairs = decisive = with_rejected = 0

def scan():
    global tops, common_pairs, decisive, with_rejected
    for w in range(n):
        if len(set(word[w])) != 3:
            continue
        tops += 1
        L = ell[w]
        ids = np.flatnonzero(flags(ideal[w]))
        # Each y <= w contributes once to the upward count of each deletion.
        counts = np.bincount(padded[ids].ravel(), minlength=n+1)
        degrees = lengths[ids] + counts[ids]
        assert degrees.min() >= L and degrees[-1] == L
        common = (descents[ids] & dr[w]) != 0
        common_pairs += int(common.sum())
        zero = ids[common & (degrees == L)]
        positive = ids[degrees > L].tolist()
        if not positive or not zero.size:
            continue

        # Detect a positive witness above x independently of its adjacency to x.
        below_positive = flags(reduce(or_, map(ideal.__getitem__, positive), 0))
        bases = zero[below_positive[zero] != 0].tolist()
        if not bases:
            continue
        pset = set(positive)
        for x in bases:
            J = dr[x] & dr[w]
            pos_up = [y for y in up[x] if y in pset]
            k = sum((dr[y] & J) == J for y in pos_up)
            decisive += 1
            hist[k] += 1
            by_size[J.bit_count(), k] += 1
            by_length[L] += 1
            with_rejected += k < len(pos_up)
            if k:
                continue

            z = min((v for v in positive if (ideal[v] >> x) & 1),
                    key=lambda v: ((dr[v] & J) != J, ell[v], v))
            neighbors = [y for y in up[x] if (ideal[w] >> y) & 1]
            assert len(neighbors) == L - ell[x]
            print("COUNTEREXAMPLE; J =", tuple(s for s in range(3) if J & (1 << s)))
            print("role word length degree defect right_descents")
            for role, v in (("x", x), ("w", w), ("z", z)):
                d = ell[v] + int(counts[v])
                print(role, name(v), ell[v], d, d-L, desc(v))
            print("all upward neighbors: word length degree defect right_descents",
                  "eligible deletion_position_in_word_giving_x(1-based)")
            for y in neighbors:
                d = ell[y] + int(counts[y])
                print(name(y), ell[y], d, d-L, desc(y), (dr[y] & J) == J,
                      down[y].index(x)+1)
            return
    print("NO COUNTEREXAMPLE")
    print("full-support tops:", tops, "common-descent pairs including x=w:", common_pairs)
    print("decisive pairs:", decisive)
    print("eligible-positive histogram:", {k: hist[k] for k in range(max(hist, default=0)+1)})
    print("(|J|, eligible-positive count) histogram:", sorted(by_size.items()))
    print("decisive pairs by top length:", sorted(by_length.items()))
    print("decisive pairs also having a rejected positive neighbor:", with_rejected)

scan()
```
