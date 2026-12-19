```python
from collections import Counter
from fractions import Fraction
from math import lcm

n = 12
N = 1 << n
H = N // 2
M = n * (n + 1) // 2
D = lcm(*range(1, M + 1))
weight = [0] + [(-1)**(j-1) * (D // j) for j in range(1, M + 1)]

P = [tuple(k for k in range(n, 0, -1) if a & (1 << (k-1))) for a in range(N)]
size = list(map(sum, P))
stride = n + 1
diagram = [sum(((1 << k)-1) << (stride*i+i) for i, k in enumerate(p)) for p in P]
ordered = sorted(range(N), key=size.__getitem__, reverse=True)

# Covers adding the same cell share a bucket. Row-major order gives exactly
# one path from each subdiagram to each superdiagram in a zeta transform.
edges = [[] for _ in range(n*n)]
for a, p in enumerate(P):
    for i, k in enumerate(p + (0,)):
        if k == n or (i and p[i-1] <= k+1):
            continue
        b = (a ^ (1 << (k-1)) if k else a) | (1 << k)
        assert diagram[b] == diagram[a] | (1 << (stride*i+i+k))
        assert size[b] == size[a]+1
        edges[n*i+i+k].append((a, b))
edges = [sorted(e, key=lambda pair: -size[pair[0]]) for e in edges if e]

def slopes(mu, probe=None):
    m = diagram[mu]
    ok = [(s & m) == m for s in diagram]
    low = [a for a in ordered if a < H and ok[a] and a != mu]
    high = [a for a in ordered if a >= H and ok[a]]
    targets = high.copy()
    groups = [[e for e in group if ok[e[0]]] for group in edges]
    x = list(map(int, ok))
    x[mu] = 0  # C_1 = 1 on every proper superdiagram
    score = [0]*N
    for b in high:
        score[b] = D
    chain = [1] if probe is not None else []
    last = M if probe is None else size[probe]
    for j in range(2, last-size[mu]+1):
        cut = size[mu]+j
        y = x.copy()
        for group in groups:
            while group and size[group[-1][0]] < cut-1:
                group.pop()
            for a, b in group:
                y[b] += y[a]
        while low and size[low[-1]] < cut:
            low.pop()
        while high and size[high[-1]] < cut:
            high.pop()
        for b in low:
            y[b] -= x[b]
        w = weight[j]
        for b in high:
            y[b] -= x[b]
            score[b] += w*y[b]
        if probe is not None:
            chain.append(y[probe])
        x = y
    return targets, score, chain

# A nonempty row is one horizontal interval. Its component reaches the
# next row iff their column masks intersect. Padding prevents carry spill.
ones = sum(((1 << n)-1) << (stride*i) for i in range(n))
guards = sum(1 << (stride*i+n) for i in range(n))
def connected(s):
    overlap = s & (s >> stride)
    return ((s+ones) & guards).bit_count() == 1 + ((overlap+ones) & guards).bit_count()

hist = Counter()
best = second = None
witness = witness2 = None
ties = 0
negative = []
zero_connected = []
for mu in range(H):
    targets, score, _ = slopes(mu)
    for b in targets:
        v = score[b]
        c = connected(diagram[b] ^ diagram[mu])
        hist[c, (v > 0) - (v < 0)] += 1
        if v < 0:
            negative.append((mu, b, v))
        elif v == 0 and c:
            if len(zero_connected) < 3:
                zero_connected.append((P[b], P[mu]))
        elif v > 0:
            if best is None or v < best:
                second, witness2 = best, witness
                best, witness, ties = v, (mu, b), 1
            elif v == best:
                ties += 1
            elif second is None or v < second:
                second, witness2 = v, (mu, b)
    if (mu+1) % 512 == 0:
        print("inner masks finished:", mu+1, "intervals:", sum(hist.values()), flush=True)

assert sum(hist.values()) == 3848222 - 1352078
print("D =", D)
for c in (True, False):
    print("connected" if c else "disconnected",
          "(negative, zero, positive):", tuple(hist[c, s] for s in (-1, 0, 1)))
print("connected zero examples:", zero_connected)
for name, v, pair in [("minimum positive", best, witness), ("next distinct", second, witness2)]:
    if pair is not None:
        mu, b = pair
        print(name, Fraction(v, D), "lambda =", P[b], "mu =", P[mu])
print("minimum multiplicity:", ties, flush=True)

def filling_check(mu, b):
    # Independent DP: introduce each filling value in turn, choosing its
    # whole suffix in each row, top to bottom. No single-cell cover table.
    outer = P[b]
    h = len(outer)
    inner = P[mu] + (0,)*(h-len(P[mu]))
    states = []
    def build(prefix, cap):
        i = len(prefix)
        if i == h:
            states.append(prefix)
            return
        for k in range(inner[i], min(outer[i], cap)+1):
            build(prefix+(k,), max(0, k-1))
    build((), n)
    index = {p: i for i, p in enumerate(states)}
    rows = []
    for i in range(h):
        moves = []
        for q, p in enumerate(states):
            floor = max(inner[i], p[i+1]+1 if i+1 < h and p[i+1] else 0)
            if floor < p[i]:
                moves.append((q, [index[p[:i]+(k,)+p[i+1:]] for k in range(floor, p[i])]))
        rows.append(moves)
    x = [0]*len(states)
    x[index[inner]] = 1
    d = size[b]-size[mu]
    values = [0]
    for _ in range(d+1):
        for moves in rows:
            y = x.copy()
            for q, src in moves:
                for p in src:
                    y[q] += x[p]
            x = y
        values.append(x[index[outer]])
    diff = values
    chain = []
    while len(diff) > 1:
        diff = [v-u for u, v in zip(diff, diff[1:])]
        chain.append(diff[0])
    assert chain.pop() == 0
    return values, chain

checks = negative + ([(witness[0], witness[1], best)] if witness else [])
for mu, b, v in checks:
    _, _, chain = slopes(mu, probe=b)
    values, independent = filling_check(mu, b)
    assert independent == chain
    assert sum(w*c for w, c in zip(weight[1:], chain)) == v
    print("verified lambda =", P[b], "mu =", P[mu], "slope =", Fraction(v, D),
          "Omega(0..3) =", values[:4], "C_d =", chain[-1])
    if v < 0:
        print("negative certificate C_1..C_d =", chain)
```
