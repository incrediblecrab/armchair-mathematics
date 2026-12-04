```python
from itertools import product, combinations
from functools import reduce
from operator import or_
import numpy as np

# A word is in host order; its letters are offsets in its packet of sites.
W = [w for k in range(1, 5) for w in product(range(4), repeat=k)]
n = len(W)
idx = {w: i for i, w in enumerate(W)}
rev = [idx[w[::-1]] for w in W]
cost = [4 - len(w) for w in W]
short = [max(w) < 3 for w in W]
bylen = {k: [i for i, w in enumerate(W) if len(w) == k] for k in range(1, 5)}
orders = ((0, 4, 1, 3, 2), (4, 0, 3, 1, 2))

def pair_matrix(strict_blue):
    A = np.ones((n, n), dtype=bool)
    for k, I in bylen.items():
        X = np.array([W[i] for i in I])
        for l, J in bylen.items():
            Y = np.array([W[j] for j in J])
            terms = set()
            for s in combinations(range(k + l), 5):
                for order in orders:
                    path = [s[t] for t in order]
                    term = set()
                    for x, y in zip(path, path[1:]):
                        x, y = sorted((x, y))
                        if x < k <= y:
                            term.add((x, y-k))
                    terms.add(frozenset(term))
            bad = np.zeros((len(I), len(J)), dtype=bool)
            for term in terms:
                if any(t < term for t in terms):
                    continue
                hit = np.ones_like(bad)
                for x, y in term:
                    if strict_blue:
                        hit &= X[:, x, None] >= Y[None, :, y]
                    else:
                        hit &= X[:, x, None] > Y[None, :, y]
                bad |= hit
            A[np.ix_(I, J)] = ~bad
    return A

A = [pair_matrix(False), pair_matrix(True)]
bits = lambda ids: sum(1 << int(i) for i in ids)
pred, closing = [], []
for mat in A:
    pred.append([tuple(map(int, np.flatnonzero(row))) for row in mat.T])
    # In reversed host order the closing pair is last[::-1], first[::-1].
    closing.append([bits(np.flatnonzero(row)) for row in mat[np.ix_(rev, rev)]])
print("ordinary words, three-site words:", n, sum(short))
print("ordinary->ordinary safe pairs:", int(A[0].sum()))
print("ordinary->three-site safe pairs:", int(A[0][:, short].sum()))
print("three-site->ordinary safe pairs:", int(A[1][short, :].sum()))

# First pass: exact maximum for the relaxation checking every ordinary pair
# and the closing pair alone. Audit backtracked optima on the FULL coloring.
D = 4
def init(is_short):
    r = [[0]*n for _ in range(D+1)]
    for v in range(n):
        if not is_short or short[v]:
            r[cost[v]][v] = 1 << v
    return r

def step(r, strict, dst_short):
    out = [[0]*n for _ in range(D+1)]
    cache = {}
    for v, P in enumerate(pred[strict]):
        if dst_short and not short[v]:
            continue
        if P not in cache:
            cache[P] = [reduce(or_, map(row.__getitem__, P), 0) for row in r]
        vals = cache[P]
        for d in range(cost[v], D+1):
            out[d][v] = vals[d-cost[v]]
    return out

def optimum(hist, p):
    b = len(hist)
    C = closing[int(p == b-1)]
    for d, row in enumerate(hist[-1]):
        for v in range(n):
            z = row[v] & C[v]
            if not z:
                continue
            bit = z & -z
            walk = [v]
            rem = d
            for j in range(b-1, 0, -1):
                rem -= cost[v]
                v = next(u for u in pred[int(j-1 == p)][v]
                         if hist[j-1][rem][u] & bit)
                walk.append(v)
            assert bit == 1 << v and rem == cost[v]
            return 4*b-d, [W[u] for u in reversed(walk)]
    raise AssertionError("Deficit four is attainable with constant packets")

def audit(words, p):
    b = len(words)
    sites, offset = [], 0
    for j, w in enumerate(words):
        sites.extend(offset+x for x in w)
        offset += 3 if j == p else 4
    N = len(sites)
    red = [[min(abs(x-y), offset-abs(x-y)) <= 3 for y in sites] for x in sites]
    f = r = 0
    for i, j, k, l, m in combinations(range(N), 5):
        if red[i][m] and red[j][l]:
            f += red[j][m] and red[k][l]
            r += red[i][l] and red[j][k]
    blue = 0
    for i in range(N):
        paths = [int(j == i) for j in range(N)]
        for _ in range(b-1):
            paths = [sum(paths[h] for h in range(i, j) if not red[h][j])
                     for j in range(N)]
        blue += sum(paths[j] for j in range(i+1, N) if not red[i][j])
    assert blue == 0
    return f, r, blue

upper = {b: [] for b in range(7, 15)}
best = {}
for p in range(14):
    hist = [init(p == 0)]
    for j in range(1, 14):
        hist.append(step(hist[-1], int(j-1 == p), j == p))
        b = j+1
        if b >= 7 and p < b:
            size, words = optimum(hist, p)
            upper[b].append(size)
            if b not in best or size > best[b][0]:
                best[b] = size, p, words
            if b == 7:
                print("b=7, short index, relaxed optimum, F/R/blue, words:",
                      p, size, audit(words, p), ["".join(map(str,w)) for w in words],
                      flush=True)
for b in upper:
    print("b, target, relaxed maxima by short index:", b, 4*b-2, upper[b])
    size, p, words = best[b]
    if b > 7 and size >= 4*b-2:
        cert = audit(words, p)
        print("full audit at best relaxed word:", b, p, size, cert)
        if cert == (0, 0, 0):
            print("COUNTEREXAMPLE:", b, p, words)
            break
```
