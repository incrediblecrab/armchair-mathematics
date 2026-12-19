```python
from collections import Counter, defaultdict
from functools import cache

A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
U = tuple("abc".index(c) for c in "ababcbcbc")
L = len(U) + 6

def text(word):
    return "".join("abc"[j] for j in word) or "e"

# Breadth-first enumeration in the faithful integral root representation.
# step[v][j] is right multiplication. The extra outer layer handles descents.
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)
mats, words, index, step = [identity], [()], {identity: 0}, []
for v, M in enumerate(mats):
    if len(words[v]) > L:
        break
    row = []
    for j in range(3):
        N = tuple(M[3*i+k] - M[3*i+j]*A[j][k]
                  for i in range(3) for k in range(3))
        if N not in index:
            index[N] = len(mats)
            mats.append(N)
            words.append(words[v] + (j,))
        h = index[N]
        delta = len(words[h]) - len(words[v])
        assert abs(delta) == 1 and all(delta*M[3*i+j] >= 0 for i in range(3))
        row.append(h)
    step.append(tuple(row))

length = list(map(len, words))

def walk(v, word):
    for j in word:
        v = step[v][j]
    return v

assert length[walk(0, U)] == len(U)
small = [v for v in range(len(words)) if length[v] <= 6]
tops = {}
for p in small:
    middle = walk(p, U)
    if length[middle] != length[p] + len(U):
        continue
    for r in small:
        if length[p] + length[r] > 6:
            break
        w = walk(middle, words[r])
        if length[w] == length[p] + len(U) + length[r]:
            tops.setdefault(w, (p, r))

def interval(word):
    V = {0}
    for j in word:
        V.update({step[v][j] for v in V})
    return V

@cache
def down(v):
    word = words[v]
    ends = tuple(walk(0, word[:i] + word[i+1:]) for i in range(len(word)))
    assert len(set(ends)) == length[v] and all(length[u] < length[v] for u in ends)
    return ends

def project(v, j):
    h = step[v][j]
    return h if length[h] > length[v] else v

def embedding(v, word):
    # Return one-based positions spelling a reduced expression for v.
    remaining, positions = v, []
    for i in reversed(range(len(word))):
        h = step[remaining][word[i]]
        if length[h] < length[remaining]:
            positions.append(i + 1)
            remaining = h
    positions.reverse()
    assert remaining == 0 and walk(0, tuple(word[i-1] for i in positions)) == v
    return positions

columns = ("tops", "tops_with_defect", "top_j_pairs", "maximal_x_triples",
           "zero_x_below_positive_triples", "hits")
rows, hist = defaultdict(Counter), Counter()
first_hit = closest = None

for w, (p, r) in sorted(tops.items()):
    topword = words[p] + U + words[r]
    V = interval(topword)
    up = {v: [] for v in V}
    for v in V:
        for u in down(v):
            up[u].append(v)
    d = {v: length[v] + len(up[v]) for v in V}
    q = {v: d[v] - length[w] for v in V}
    assert min(q.values()) >= 0 and q[w] == 0

    # Propagate one positive witness to every vertex in its Bruhat lower closure.
    above = {v: v for v in V if q[v] > 0}
    stats = rows[length[w]]
    stats["tops"] += 1
    stats["tops_with_defect"] += bool(above)
    for v in sorted(V, key=length.__getitem__, reverse=True):
        if v in above:
            for u in down(v):
                above.setdefault(u, above[v])

    for j in range(3):
        if project(w, j) != w:
            continue
        stats["top_j_pairs"] += 1
        assert all(step[v][j] in V and q[v] == q[step[v][j]] for v in V)
        for x in sorted(V):
            if project(x, j) != x:
                continue
            stats["maximal_x_triples"] += 1
            if q[x] != 0 or x not in above:
                continue
            stats["zero_x_below_positive_triples"] += 1
            neighbors = {project(u, j) for u in up[x]}
            assert x not in neighbors and neighbors <= V
            positive = sorted(y for y in neighbors if q[y] > 0)
            k = len(positive)
            hist[k] += 1
            if k:
                if closest is None or k < closest[0]:
                    closest = (k, text(topword), "abc"[j], text(words[x]), d[x],
                               [(text(words[y]), d[y]) for y in positive])
                continue
            stats["hits"] += 1
            if first_hit is not None:
                continue
            z = project(above[x], j)
            assert q[z] > 0
            zw = embedding(z, topword)
            zword = tuple(topword[i-1] for i in zw)
            xz = embedding(x, zword)
            xword = tuple(zword[i-1] for i in xz)
            first_hit = {
                "p,U,r": (text(words[p]), text(U), text(words[r])),
                "j": "abc"[j], "w": text(topword), "length(w)": length[w],
                "x": text(xword), "z": text(zword), "degree(x)": d[x], "degree(z)": d[z],
                "z positions in w (1-based)": zw, "x positions in z (1-based)": xz,
                "all upward endpoints, coset maxima, degrees at maxima":
                    [(text(words[u]), text(words[project(u, j)]), d[project(u, j)]))
                     for u in sorted(up[x])]
            }

print("length", *columns)
for n, stats in sorted(rows.items()):
    print(n, *(stats[c] for c in columns))
print("total", *(sum(s[c] for s in rows.values()) for c in columns))
print("distinct positive projected neighbors -> eligible triples:", dict(sorted(hist.items())))
print("first counterexample:", first_hit)
if first_hit is None and closest is not None:
    print("minimum nonzero example (count,w,j,x,d(x),positive maxima with degrees):", closest)
```
