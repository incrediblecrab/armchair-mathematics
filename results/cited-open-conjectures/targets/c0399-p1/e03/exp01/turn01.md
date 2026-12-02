```python
from pathlib import Path
from math import lcm

def replay(initial, arrows, rounds):
    # All arrows are Delta arrows, oriented black -> white; Gamma is empty.
    black = sorted({i for i, j in arrows})
    white = sorted({j for i, j in arrows})
    assert set(black).isdisjoint(white)
    assert sorted(black + white) == list(range(len(initial)))
    neighbors = [[] for _ in initial]
    for i, j in arrows:
        neighbors[i].append(j)
        neighbors[j].append(i)

    x = list(initial)
    trace, returns = [], []
    for r in range(1, rounds + 1):
        sums = []
        for side in (black, white):
            d = [sum(x[j] for j in neighbors[k]) for k in side]
            sums.extend(d)
            for k, s in zip(side, d):
                x[k] = max(0, s) - x[k]
        trace.append((tuple(sums), tuple(x)))
        if tuple(x) == initial:
            returns.append(r)
    return trace, returns

a2 = ((2, 1), [(0, 1)], 5)
a3 = ((1, 1, 2), [(0, 1), (0, 2)], 6)
for name, data in (("A2", a2), ("A3", a3)):
    trace, returns = replay(*data)
    print(name, "(Delta sums, state after round):", trace)
    print("returns:", returns, "reds:", sum(s < 0 for row, _ in trace for s in row))

P = lcm(a2[2], a3[2])
trace, returns = replay(a2[0] + a3[0], [(0, 1), (2, 3), (2, 4)], P)
sums = [s for row, _ in trace for s in row]
print("joint return rounds:", returns, "red/blue/tied:",
      tuple(sum(test(s) for s in sums) for test in
            (lambda s: s < 0, lambda s: s > 0, lambda s: s == 0)),
      "minimum absolute gap:", min(map(abs, sums)), "h_Gamma*n:", 2*5)

# Locate task-provided sources for the scope check, without network access.
dirs = [Path("."), *(Path(p) for p in ("papers", "sources", "references", "files", "data"))]
matches = set()
for d in dirs:
    if d.is_dir():
        for pattern in ("*2510.18031*", "*2610.02548*", "*[Cc]lassification*", "hand-checks.md"):
            matches.update(d.glob(pattern))
print("Local source candidates:", sorted(map(str, matches)))
```
