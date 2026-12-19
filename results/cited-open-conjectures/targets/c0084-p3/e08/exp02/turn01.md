```python
from collections import Counter, defaultdict
from itertools import combinations

N = 18
P = list(combinations(range(4), 2))
cross = {k for k, (i, j) in enumerate(P) if i < 2 <= j}
complement = [tuple(h for h in range(4) if h not in pair) for pair in P]

def step(a, s):
    b, c, d, e = a
    return ((e-4, c, d, b+4), (c, b, d, e),
            (b, d, c, e), (b, c, e, d))[s]

def maximal(a):
    return a[0] > a[1] and a[2] > a[3]

W = [(1, 2, 3, 4)]
index = {W[0]: 0}
word, parent = [()], [-1]
for v, a in enumerate(W):
    if len(word[v]) == N:
        continue
    for s in range(4):
        b = step(a, s)
        if b not in index:
            index[b] = len(W)
            W.append(b)
            word.append(word[v] + (s,))
            parent.append(v)

L = list(map(len, word))
R = [[index.get(step(a, s), -1) for s in range(4)] for a in W]
M = list(map(maximal, W))
key = [[(a[h], a[m]) for h, m in complement] for a in W]
assert all(L[v] == sum(abs((a[j]-a[i])//4) for i, j in P)
           for v, a in enumerate(W))

# For v=p*s, the deletions are p and u*s for every deletion u of p.
# No test for reducedness is imposed on the resulting expression.
down = [[] for _ in W]
for v in range(1, len(W)):
    p, s = parent[v], word[v][-1]
    deletions = [p] + [R[u][s] for u, _ in down[p]]
    assert len(set(deletions)) == L[v]
    for u in deletions:
        assert u >= 0 and L[u] < L[v]
        ij = tuple(i for i in range(4) if W[v][i] != W[u][i])
        k = P.index(ij)
        i, j = ij
        assert (W[v][i]-W[u][j]) % 4 == 0
        down[v].append((u, k))

stats = defaultdict(Counter)
examples = {}
for w, a in enumerate(W):
    if not (M[w] and a[3] < a[0]+4 and a[1] < a[2]
            and len(set(word[w])) == 4):
        continue
    n = L[w]
    C = stats[n]
    C["tops"] += 1
    V = {0}
    for s in word[w]:
        V |= {R[u][s] for u in V}
    assert -1 not in V
    V = sorted(V)  # BFS indices are nondecreasing in length.
    up = {u: [] for u in V}
    slices = {k: defaultdict(lambda: [0, 0]) for k in cross}
    for v in V:
        for u, k in down[v]:
            up[u].append((v, k))
        for k in cross:
            slices[k][key[v][k]][L[v] % 2] += 1
    degree = {u: L[u] + len(up[u]) for u in V}
    assert min(degree.values()) >= n and degree[w] == n

    # Find witnesses anywhere above x, independently of the neighbor test.
    witness = {}
    for u in reversed(V):
        if degree[u] > n:
            witness[u] = u
        else:
            for v, _ in up[u]:
                if L[v] == L[u]+1 and v in witness:
                    witness[u] = witness[v]
                    break

    for x in V:
        if not M[x]:
            continue
        C["pairs"] += 1
        if degree[x] != n:
            continue
        C["zero"] += 1
        if x not in witness:
            continue
        C["decisive"] += 1
        pos = [(y, k) for y, k in up[x] if degree[y] > n]
        good = [(y, k) for y, k in pos if M[y]]
        bad = [(y, k) for y, k in pos if not M[y]]
        tags = []
        for y, k in bad:
            if k not in cross:
                continue
            b = slices[k][key[x][k]]
            E, O = b[L[x] % 2], b[1-L[x] % 2]
            if E > O:
                tags.append((y, k, E, O))

        # Different slices through x are distinguished by the swapped
        # position pair. A same-slice eligible detector still counts.
        goodcolors = {k for _, k in good}
        alternatives = [bool(goodcolors - {k}) for _, k, _, _ in tags]
        C["with_eligible"] += bool(good)
        C["unique_eligible"] += len(good) == 1
        C["with_forbidden"] += bool(bad)
        C["tagged_starts"] += bool(tags)
        C["tagged_edges"] += len(tags)
        C["tagged_with_eligible"] += bool(tags and good)
        C["tagged_with_different_slice"] += any(alternatives)
        C["tagged_edges_with_different_slice"] += sum(alternatives)
        C["failures"] += not good

        labels = []
        if not good:
            labels.append("failure")
        if tags:
            labels.append("tagged")
            if good and not all(alternatives):
                labels.append("tag_with_only_same_slice_detector")
        elif bad:
            labels.append("forbidden_untagged")
        else:
            labels.append("other_decisive")
        score = (len(good), n, L[x], w, x)
        for label in labels:
            if label in examples and examples[label][0] <= score:
                continue
            z = tags[0][0] if tags else bad[0][0] if bad else witness[x]
            info = lambda v: (W[v], L[v], degree[v])
            examples[label] = (score, {
                "w_word": "".join(map(str, word[w])), "w": info(w),
                "interval_size": len(V), "x": info(x), "z": info(z),
                "eligible_up_all": [info(y) for y, k in up[x] if M[y]],
                "forbidden_positive": [info(y) for y, k in bad],
                "tags_(window,positions,E,O)": [
                    (W[y], tuple(i+1 for i in P[k]), E, O)
                    for y, k, E, O in tags]
            })

fields = ("tops pairs zero decisive with_eligible unique_eligible "
          "with_forbidden tagged_starts tagged_edges tagged_with_eligible "
          "tagged_with_different_slice tagged_edges_with_different_slice failures").split()
print("fields:", *fields)
for lo, hi in [(0, 16), (17, 17), (18, 18), (0, 18)]:
    c = sum((v for n, v in stats.items() if lo <= n <= hi), Counter())
    print((lo, hi), *(c[f] for f in fields))
for label, (_, record) in examples.items():
    print(label, record)
```
