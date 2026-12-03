```python
from itertools import combinations, product
from collections import Counter
from time import monotonic

# Independent check: use only the five induced three-class projections to
# prune orders. Do not use the outer-path or clique-tail pruning from run 1.
start = monotonic()
walk = (0, 8, 1, 7, 2, 6, 3, 5, 4)
edges = tuple(zip(walk, walk[1:]))
alphabet = "012"

# Generate forbidden projections by insertion into an actual blue AP9.
bad = set()
for letters in product(alphabet, repeat=9):
    w = "".join(letters)
    if max(map(w.count, alphabet)) <= 4 and all(
        {w[i], w[j]} != {"0", "2"} for i, j in edges
    ):
        bad.add(w)
print("forbidden words by length:", 9, len(bad))
for n in (10, 11, 12):
    bad = {w[:i] + c + w[i:] for w in bad for c in alphabet
           if w.count(c) < 4 for i in range(len(w) + 1)}
    print("forbidden words by length:", n, len(bad))

good = set()
for aa in combinations(range(12), 4):
    for bb in combinations(sorted(set(range(12)) - set(aa)), 4):
        w = "".join("0" if i in aa else "1" if i in bb else "2" for i in range(12))
        if w not in bad:
            good.add(w)
assert len(good) + len(bad) == 34650 and len(good) == 1196
possible = {(w[:i], w[j:]) for w in good
            for i in range(13) for j in range(i, 13)}

def blue(a, b):
    return (a - b) % 5 in (0, 1, 4)

def ap_count(w):
    # Count by the first two traversal vertices, extending towards the middle.
    n = len(w)
    B = [[int(i < j and blue(w[i], w[j])) for j in range(n)] for i in range(n)]
    prev = B
    for t in range(3, 10):
        cur = [[0] * n for _ in range(n)]
        if t % 2:
            for j in range(n):
                total = 0
                for i in range(j - 1, -1, -1):
                    cur[i][j] = B[i][j] * total
                    total += prev[i][j]
        else:
            for i in range(n):
                total = 0
                for j in range(i + 1, n):
                    cur[i][j] = B[i][j] * total
                    total += prev[i][j]
        prev = cur
    return sum(map(sum, prev))

def certificate(w):
    red = lambda i, j: not blue(w[i], w[j])
    mask = sum(int(red(i, j)) << bit for bit, (i, j) in
               enumerate(combinations(range(20), 2)))
    tri = sum(red(i, j) and red(i, k) and red(j, k)
              for i, j, k in combinations(range(20), 3))
    ap = sum(all(not red(s[i], s[j]) for i, j in edges)
             for s in combinations(range(20), 9))
    return hex(mask), tri, ap

# A global rotation of class names normalizes the first letter to 0.
# Use literal prefix/suffix strings, not projection bitsets.
nodes = [0] * 21
hist = Counter()
best = None
roles = [[((c + 1) % 5, "0"), (c, "1"), ((c - 1) % 5, "2")] for c in range(5)]

class Found(Exception):
    pass

def dfs(left, right, rem, pre, suf):
    global best
    d = len(left) + len(right)
    nodes[d] += 1
    if nodes[d] % 4096 == 0 and monotonic() - start > 240:
        raise TimeoutError
    if d == 20:
        w = left + right
        count = ap_count(w)
        hist[count] += 1
        if best is None or count < best[0]:
            best = (count, w)
        if count == 0:
            cert = certificate(w)
            assert cert[1:] == (0, 0)
            raise Found((w, cert))
        return
    for c in (range(5) if d else (0,)):
        if not rem[c]:
            continue
        p, s = pre.copy(), suf.copy()
        for center, role in roles[c]:
            if d % 2 == 0:
                p[center] += role
            else:
                s[center] = role + s[center]
            if (p[center], s[center]) not in possible:
                break
        else:
            rem[c] -= 1
            if d % 2 == 0:
                dfs(left + (c,), right, rem, p, s)
            else:
                dfs(left, (c,) + right, rem, p, s)
            rem[c] += 1

try:
    dfs((), (), [4]*5, [""]*5, [""]*5)
except Found as e:
    print("WITNESS (word, (mask, red triangles, blue AP9s)):", e.args[0])
except TimeoutError:
    print("PARTIAL: projection-only census timed out")
else:
    print("EXHAUSTED; full labeled words passing all five projections:", 5*sum(hist.values()))
    print("full labeled avoiding words:", 5*hist[0])
    if best is not None:
        count, w = best
        cert = certificate(w)
        assert cert[1:] == (0, count)
        print("least AP9 count among projection survivors:", count,
              "normalized multiplicity:", hist[count], "example:", w, cert)
print("normalized live nodes:", nodes)
```
