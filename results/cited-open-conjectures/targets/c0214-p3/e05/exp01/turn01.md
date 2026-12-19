```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial, lcm

n = 11
N = 1 << n
stride = n + 1
D = lcm(*range(1, 67))
weight = [0] + [(-1 if j % 2 == 0 else 1) * (D // j) for j in range(1, 67)]

parts = [tuple(k for k in range(n, 0, -1) if b & (1 << (k - 1))) for b in range(N)]
diagram = [sum(((1 << k) - 1) << (stride * i + i) for i, k in enumerate(p)) for p in parts]

# Adding the missing cells in row-major order gives exactly one path
# for each containment, so this ordered list of additions computes zeta.
by_cell = [[] for _ in range(stride * n)]
for b, p in enumerate(parts):
    for i, k in enumerate(p):
        if i + 1 < len(p) and p[i + 1] == k - 1:
            continue
        a = b ^ (1 << (k - 1))
        if k > 1:
            a ^= 1 << (k - 2)
        cell = stride * i + i + k - 1
        assert diagram[a] ^ diagram[b] == 1 << cell
        by_cell[cell].append((a, b))
edges = [edge for group in by_cell for edge in group]

def connected(s):
    reached = s & -s
    while reached != s:
        neighbors = (reached << 1) | (reached >> 1) | (reached << stride) | (reached >> stride)
        new = reached | (neighbors & s)
        if new == reached:
            return False
        reached = new
    return True

def filling_differences(lam, mu):
    # Independent filling count: sort cells by (label, row-major position).
    # In the resulting linear extension each descent forces a strict label rise.
    mu = mu + (0,) * (len(lam) - len(mu))
    lo = tuple(i + k for i, k in enumerate(mu))
    hi = tuple(i + k for i, k in enumerate(lam))
    d = sum(lam) - sum(mu)
    width = factorial(d).bit_length()  # Packed descent counts cannot carry.
    layer = {lo: {-1: 1}}
    for _ in range(d):
        after = {}
        for front, by_last in layer.items():
            for i, j in enumerate(front):
                if j == hi[i]:
                    continue
                if any(front[r] <= j < hi[r] for r in range(i)):
                    continue
                key = front[:i] + (j + 1,) + front[i + 1:]
                dest = after.setdefault(key, {})
                h = sum(v << (width if r > i else 0) for r, v in by_last.items())
                dest[i] = dest.get(i, 0) + h
        layer = after
    packed = sum(layer[hi].values())
    mask = (1 << width) - 1
    desc = [(packed >> (width * k)) & mask for k in range(d)]
    values = [sum(h * comb(t + d - 1 - k, d) for k, h in enumerate(desc) if h)
              for t in range(d + 1)]
    diffs = []
    while len(values) > 1:
        values = [b - a for a, b in zip(values, values[1:])]
        diffs.append(values[0])
    return tuple(diffs)

def run():
    tally = Counter()
    best = second = None
    ties = []
    negatives = []
    for m, inner in enumerate(diagram):
        valid = [(s & inner) == inner for s in diagram]
        states = [b for b in range(N) if valid[b]]
        ends = [b for b in states if b >= N // 2]
        moves = [(a, b) for a, b in edges if valid[a]]
        f = [0] * N
        f[m] = 1
        history = [f]
        scaled = [0] * N
        for j in range(1, 67 - inner.bit_count()):
            g = f.copy()
            for a, b in moves:
                g[b] += g[a]
            for b in states:
                g[b] -= f[b]
            if j == 1:
                assert all(g[b] == int(b != m) for b in states)
            w = weight[j]
            for b in ends:
                if g[b]:
                    scaled[b] += w * g[b]
            f = g
            history.append(f)

        for b in ends:
            s = diagram[b] ^ inner
            v = scaled[b]
            kind = "empty" if not s else "connected" if connected(s) else "disconnected"
            tally[kind, (v > 0) - (v < 0)] += 1
            if v < 0:
                chain = tuple(history[j][b] for j in range(1, s.bit_count() + 1))
                negatives.append((parts[b], parts[m], v, chain))
            if kind != "connected":
                continue
            if best is None or v < best:
                second, best = best, v
                ties = [(parts[b], parts[m])]
                best_chain = tuple(history[j][b] for j in range(1, s.bit_count() + 1))
            elif v == best:
                ties.append((parts[b], parts[m]))
            elif second is None or v < second:
                second = v

    print("intervals:", sum(tally.values()), "classification (shape, sign):", dict(sorted(tally.items())))
    assert sum(tally.values()) == 999362
    print("D:", D, "scaled connected minimum:", best, "minimum:", Fraction(best, D))
    print("all minimizing (lambda, mu):", ties)
    print("next distinct connected coefficient:", Fraction(second, D))
    for lam, mu, v, chain in negatives:
        print("negative:", lam, mu, Fraction(v, D), "C_1,...,C_d:", chain, flush=True)
        assert filling_differences(lam, mu) == chain
    print("negative entries:", len(negatives))
    lam, mu = ties[0]
    assert filling_differences(lam, mu) == best_chain
    print("independent filling differences matched all", len(best_chain),
          "chain counts at the minimum; C_1, C_2, C_d:", best_chain[0], best_chain[1], best_chain[-1])

run()
```
