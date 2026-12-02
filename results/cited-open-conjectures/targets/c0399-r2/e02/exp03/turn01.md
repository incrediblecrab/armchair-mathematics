```python
from collections import Counter
from random import Random

seed = 18031
rng = Random(seed)
V = [(i, j) for i in range(1, 4) for j in range(1, 6)]
idx = {v: k for k, v in enumerate(V)}
reps = V[:8]  # p1,p2,p3,p4,p5,q1,q2,z
orbit = [idx[min((i, j), (4-i, 6-j))] for i, j in V]

def neighbors(points):
    return tuple(idx[u] for u in points if u in idx)

cover = [(neighbors(((i-1, j), (i+1, j))),
          neighbors(((i, j-1), (i, j+1)))) for i, j in V]

# Standalone quotient: repeated source indices mean multiplicity two.
fold = [
    ((5,),   (1,)),   ((6,),   (0, 2)), ((7,),   (1, 3)),
    ((6,),   (2, 4)), ((5,),   (3,)),   ((0, 4), (6,)),
    ((1, 3), (5, 7)), ((2, 2), (6, 6)),
]

def lift(x):
    return tuple(x[k] for k in orbit)

def replay(x0, vertices, graph):
    x = list(x0)
    halves = [[k for k, (i, j) in enumerate(vertices) if (i+j) % 2 == parity]
              for parity in (1, 0)]  # (2,3) is black
    diffs, states = [], []
    for _ in range(10):
        row = [None] * len(x)
        for half in halves:
            for k in half:
                g, b = graph[k]
                G = sum(x[j] for j in g)
                D = sum(x[j] for j in b)
                row[k] = G - D
                x[k] = max(G, D) - x[k]
        diffs.append(tuple(row))
        states.append(tuple(x))
    return diffs, states

def reds(row):
    return sum(d > 0 for d in row)

totals, ties, first_returns, pair_status = Counter(), Counter(), Counter(), Counter()
failure = example = None
for trial in range(2000):
    m, p1, p2, p4, p5, q1, z = (rng.randint(-100, 100) for _ in range(7))
    pair = []
    for side in (-1, 1):
        x = (p1, p2, m+side, p4, p5, q1, m, z)
        y = lift(x)
        dc, sc = replay(y, V, cover)
        df, sf = replay(x, reps, fold)
        assert dc == [lift(row) for row in df]
        assert sc == [lift(state) for state in sf]
        assert df[0][7] == 2*side
        if sf[-1] != x:
            raise RuntimeError(("no sweep-10 return", trial, x, dc, df, sc[-1], sf[-1]))
        if any(0 in row for row in dc):
            ties[side] += 1
            pair.append(None)
            continue

        C = sum(map(reds, dc))
        R = sum(reds(row[:8]) for row in dc)  # one cover representative per orbit
        F = sum(row[7] > 0 for row in dc)
        assert R == sum(map(reds, df)) and 2*R == C+F
        totals[side, C, R, F] += 1
        first_returns[side, sf.index(x)+1] += 1
        pair.append(dict(labels=x, fixed_diffs=[row[7] for row in df],
                         fold_red_by_sweep=list(map(reds, df)),
                         cover_red_by_sweep=list(map(reds, dc)),
                         min_abs_diff=min(abs(d) for row in dc for d in row)))
        if (C, R, F) != (60, 32, 4) and failure is None:
            failure = dict(trial=trial, side=side, counts=(C, R, F),
                           cover_labels=y, cover_diffs=dc, cover_return=sc[-1],
                           fold_labels=x, fold_diffs=df, fold_return=sf[-1])
    status = tuple(p is not None for p in pair)
    pair_status[status] += 1
    if all(status) and example is None:
        example = (trial, pair)

print("seed, range, paired trials:", seed, (-100, 100), 2000)
print("generic (side, cover red, fold red, fixed red):", sorted(totals.items()))
print("discarded for ties by side:", sorted(ties.items()))
print("generic (side, first return sweep):", sorted(first_returns.items()))
print("paired genericity (-,+):", sorted(pair_status.items()))
print("first fully generic pair (order p1,p2,p3,p4,p5,q1,q2,z):", example)
print("first discrepancy:", failure)
```
