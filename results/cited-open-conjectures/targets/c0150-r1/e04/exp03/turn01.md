```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

P = 998244353
POINTS = (3, 243)

def words(k):
    N = 1 << k
    def visit(w, tail, used):
        if len(w) == N + k - 1:
            assert tail == 0 and used.bit_count() == N
            yield w
            return
        for bit in (0, 1):
            edge = 2 * tail + bit
            if not (used >> edge) & 1:
                yield from visit(w + str(bit), edge % (N // 2), used | (1 << edge))
    yield from visit("0" * k, 0, 1)

def unrooted_code(w):
    g = [[] for _ in range(3 * len(w))]
    def edge(u, v):
        g[u].append(v)
        g[v].append(u)
    for i, bit in enumerate(w):
        r = 3 * i
        edge(r, r + 1)
        edge(r if bit == "0" else r + 1, r + 2)
        if i:
            edge(r - 3, r)
    deg = list(map(len, g))
    leaves = [v for v, d in enumerate(deg) if d == 1]
    left = len(g)
    while left > 2:
        left -= len(leaves)
        new = []
        for v in leaves:
            for u in g[v]:
                deg[u] -= 1
                if deg[u] == 1:
                    new.append(u)
        leaves = new
    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(u, v) for u in g[v] if u != parent)) + ")"
    if left == 1:
        return (rooted(leaves[0], -1),)
    u, v = leaves
    return tuple(sorted((rooted(u, v), rooted(v, u))))

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for j, t in enumerate(b):
        if t:
            for i, s in enumerate(a):
                c[i + j] += s * t
    return [s % P for s in c]

def evaluator(m, q):
    inv = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 3*m + 1)]
    def L(a):
        return sum(x*t for x, t in zip(a, inv)) % P
    h = inv[1]
    # Conditional weights for a root of weight z, coefficients in ascending order.
    B = ([0, h*h % P, -2*h % P, 1],
         [0, (h*h - inv[2]) % P, -h % P, 1])
    W = [[]]
    prev = [[1]]
    for size in range(1, m + 1):
        row = [multiply(prev[0], B[0])]
        row.extend(multiply(a, B[1]) for a in prev)
        W.append([L(a) for a in row])  # index by interval size and number of ones
        prev = row
    assert W[1][0] == W[1][1]

    def evaluate(w):
        # Marked inclusion-exclusion, grouped by the last interval of a prefix.
        dp = [[1]]
        for i in range(1, m + 1):
            row = [0] * i
            ones = 0
            for t in range(1, i + 1):
                ones += w[i-t]
                weight = W[t][ones] * (-1 if t % 2 == 0 else 1)
                for j, a in enumerate(dp[i-t]):
                    row[j+t-1] += weight * a
            dp.append([a % P for a in row])

        # Independent y=1 computation: append a block conditioned on its root color.
        fixed, total = [0], 1
        for bit in w:
            fixed = multiply([total] + [-x for x in fixed[1:]], B[bit])
            total = L(fixed)
        assert total == sum(dp[-1]) % P
        return total, tuple(dp[-1])
    return evaluate

def stats(keys):
    counts = Counter(keys)
    return len(counts), sum(comb(n, 2) for n in counts.values()), max(counts.values())

def discriminant(values):
    prod = 1
    for a, b in combinations(values, 2):
        prod = prod * (a-b) % P
    return prod*prod % P

for k, expected in ((4, 16), (5, 2048)):
    raw = list(words(k))
    m = (1 << k) + k - 1
    assert len(set(raw)) == len(raw) == expected
    for t in range(1, k + 1):
        def windows(w):
            return Counter(w[i:i+t] for i in range(m-t+1))
        target = windows(raw[0])
        assert all(windows(w) == target for w in raw)
    groups = defaultdict(list)
    for w in raw:
        groups[unrooted_code(w)].append(w)
    reps = sorted(min(g) for g in groups.values())
    print("k, blocks, vertices, words, unrooted trees, pairs:",
          k, m, 3*m, len(raw), len(reps), comb(len(reps), 2), flush=True)

    full, layers = {}, {}
    for q in POINTS:
        evaluate = evaluator(m, q)
        results = [evaluate(tuple(map(int, w))) for w in reps]
        full[q], layers[q] = zip(*results)
        print("q =", q, "common layers below k:",
              [len({a[j] for a in layers[q]}) for j in range(k)],
              "layer k (classes,tied pairs,max class):", stats(a[k] for a in layers[q]),
              "full (classes,tied pairs,max class):", stats(full[q]),
              "full squared-difference product:", discriminant(full[q]), flush=True)

    alive = [list(range(len(reps)))]
    for j in range(m):
        buckets = []
        for group in alive:
            by = defaultdict(list)
            for i in group:
                by[tuple(layers[q][i][j] for q in POINTS)].append(i)
            buckets.extend(g for g in by.values() if len(g) > 1)
        if j >= k:
            print("joint pairs tied through layer", j, ":", sum(comb(len(g), 2) for g in buckets))
        if not buckets:
            a, b = alive[0][:2]
            print("last-layer example; first differing layer", j,
                  [(reps[i], tuple(layers[q][i][j] for q in POINTS),
                    tuple(full[q][i] for q in POINTS)) for i in (a, b)])
            break
        alive = buckets

    byfull = defaultdict(list)
    for i, w in enumerate(reps):
        byfull[tuple(full[q][i] for q in POINTS)].append(w)
    print("full joint collision groups:", [g for g in byfull.values() if len(g) > 1], flush=True)
```
