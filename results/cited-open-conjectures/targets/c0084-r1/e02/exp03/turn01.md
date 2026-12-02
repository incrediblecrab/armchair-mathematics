```python
from collections import Counter
from math import inf

L = 14
A = ((2, -2, -1), (-2, 2, -1), (-1, -1, 2))
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def right_product(M, s):
    return tuple(M[3*r+j] - M[3*r+s]*A[s][j]
                 for r in range(3) for j in range(3))

# BFS IDs are nondecreasing in length. -1 denotes a step outside the ball.
mat = [identity]
index = {identity: 0}
word = [()]
R = []
i = 0
while i < len(mat):
    row = []
    for s in range(3):
        M = right_product(mat[i], s)
        j = index.get(M, -1)
        if j == -1 and len(word[i]) < L:
            j = index[M] = len(mat)
            mat.append(M)
            word.append(word[i] + (s,))
        row.append(j)
    R.append(row)
    i += 1

ell = list(map(len, word))
assert all(R[j][s] == i and abs(ell[j] - ell[i]) == 1
           for i, row in enumerate(R) for s, j in enumerate(row) if j != -1)
cmax = [row[2] != -1 and ell[row[2]] < ell[i] for i, row in enumerate(R)]

def evaluate(v):
    x = 0
    for s in v:
        x = R[x][s]
        assert x != -1
    return x

def name(x):
    return ''.join("abc"[s] for s in word[x]) or "e"

# Strong exchange: retain every deletion product, even a nonreduced one.
down = []
for y, v in enumerate(word):
    D = tuple(evaluate(v[:k] + v[k+1:]) for k in range(len(v)))
    assert len(set(D)) == ell[y] and all(ell[x] < ell[y] for x in D)
    down.append(D)

tops = Counter()
by_length = [Counter() for _ in range(L+1)]
maximal_detector = Counter()
examples = {}

def certificate(w, x, up, degree, dist):
    path = [x]
    while dist[path[-1]] > 0:
        u = path[-1]
        path.append(min(y for y in up[u] if dist[y] == dist[u]-1))
    return dict(w=name(w), length_w=ell[w], degree_w=degree[w],
                interval_size=len(up), x=name(x), z=name(path[-1]),
                path_words_and_degrees=[(name(u), degree[u]) for u in path],
                full_up_degree_hist=dict(sorted(Counter(degree[y] for y in up[x]).items())),
                cmax_up_degree_hist=dict(sorted(Counter(degree[y] for y in up[x]
                                                        if cmax[y]).items())))

for w, v in enumerate(word):
    if not cmax[w]:
        continue
    n = ell[w]
    tops[n] += 1
    I = {0}
    for s in v:
        I |= {R[u][s] for u in I}
    assert -1 not in I and w in I
    up = {u: [] for u in I}
    for y in I:
        for u in down[y]:
            up[u].append(y)
    degree = {u: len(down[u]) + len(up[u]) for u in I}
    assert degree[w] == n and min(degree.values()) >= n
    assert all(R[u][2] in I and degree[u] == degree[R[u][2]] for u in I)

    dist = {}
    for u in sorted(I, reverse=True):
        dist[u] = (0 if degree[u] > n else
                   1 + min((dist[y] for y in up[u]), default=inf))

    for x in sorted(I):
        if not cmax[x]:
            continue
        d = dist[x]
        by_length[n][d] += 1
        if d == 0 or d == inf:
            continue
        has_max = any(cmax[y] and degree[y] > n for y in up[x])
        maximal_detector[n] += int(has_max)
        category = ("distance_at_least_two" if d >= 2 else
                    "distance_one_maximal_detector" if has_max else
                    "distance_one_only_nonmaximal_detectors")
        if category not in examples:
            examples[category] = certificate(w, x, up, degree, dist)

print("ball size:", len(mat), "spheres:", sorted(Counter(ell).items()))
print("length tops maximal_pairs dist0 dist1 dist2plus distInf dist1_with_maximal_detector")
for n in range(1, L+1):
    h = by_length[n]
    print(n, tops[n], sum(h.values()), h[0], h[1],
          sum(count for d, count in h.items() if 2 <= d < inf),
          h[inf], maximal_detector[n])
total = sum(by_length, Counter())
print("total tops:", sum(tops.values()), "maximal pairs:", sum(total.values()),
      "exact distance histogram:", sorted(total.items()),
      "one-step cases with maximal detector:", sum(maximal_detector.values()))
for key, value in examples.items():
    print(key, value)
```
