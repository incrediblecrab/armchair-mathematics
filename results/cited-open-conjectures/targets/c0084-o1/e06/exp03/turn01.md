```python
from collections import Counter, defaultdict
from itertools import product

axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
roots = axes + [tuple(int(k == i) + s * int(k == j) for k in range(3))
                for i in range(3) for j in range(i + 1, 3) for s in (1, -1)]

def length(p):
    dots = [sum(a*b for a, b in zip(r, p)) for r in roots]
    return sum(abs(v) - (v > 0) for v in dots)

def bounds(p):
    a, b, c = sorted(map(abs, p), reverse=True)
    return a, a+b, a+b+c

def line_key(p, r):
    i = next(i for i in range(3) if r[i])
    return tuple(p[j] - r[j]*p[i] for j in range(3) if j != i)

points = [p for p in product(range(-7, 8), repeat=3) if sum(p) % 2 == 0]
L0 = {p: length(p) for p in points}
points.sort(key=lambda p: (L0[p], p))
B = {p: bounds(p) for p in points}
keys = {p: [line_key(p, r) for r in roots] for p in points}

total = Counter()
by_a = defaultdict(Counter)
hist = Counter()
best_key = best = first_rise = None

for a in range(8):
    for b in range(a + 1):
        for c in range(b + 1):
            if (a+b+c) % 2:
                continue
            lam = (a, b, c)
            D = 5*a + 3*b + c
            P = [p for p in points if B[p][0] <= a and B[p][1] <= a+b
                 and B[p][2] <= a+b+c]
            n = len(P)
            L = [L0[p] for p in P]
            assert P[-1] == (-a, -b, -c) and L[-1] == D and L.count(D) == 1

            degree, down = [0]*n, [0]*n
            up = [[] for _ in P]
            for k in range(9):
                lines = defaultdict(list)
                for i, p in enumerate(P):
                    lines[keys[p][k]].append(i)
                for line in lines.values():
                    assert all(L[i] < L[j] for i, j in zip(line, line[1:]))
                    for h, i in enumerate(line):
                        degree[i] += len(line) - 1
                        down[i] += h
                        up[i].extend(line[h+1:])

            q = [d-D for d in degree]
            assert down == L and min(q) == 0 and q[-1] == 0
            if lam == (1, 1, 0):
                origin = P.index((0, 0, 0))
                assert q[origin] == 4 and len(up[origin]) == 12
                assert all(sum(v != 0 for v in P[j]) == 2 for j in up[origin])

            reach, via_covers = [False]*n, [False]*n
            next_cover = [None]*n
            stats = Counter(tops=1, pairs=n, zero=q.count(0),
                            tops_with_positive=int(max(q) > 0))
            for i in reversed(range(n)):
                U = up[i]
                reach[i] = q[i] > 0 or any(reach[j] for j in U)
                next_cover[i] = next((j for j in U if L[j] == L[i]+1
                                      and via_covers[j]), None)
                via_covers[i] = q[i] > 0 or next_cover[i] is not None
                assert reach[i] == via_covers[i]

                rises = [j for j in U if q[j] > q[i]]
                stats["rising_edges"] += len(rises)
                if rises and first_rise is None:
                    j = rises[0]
                    first_rise = (lam, (P[i], L[i], q[i]), (P[j], L[j], q[j]))

                if q[i] != 0 or not reach[i]:
                    continue
                detectors = [j for j in U if q[j] > 0]
                h = len(detectors)
                hist[h] += 1
                stats["need_detection"] += 1
                stats["misses"] += int(h == 0)
                stats["no_positive_cover"] += int(all(L[j] != L[i]+1 for j in detectors))
                key = (h, D, lam, L[i], P[i])
                if best_key is None or key < best_key:
                    best_key = key
                    path = [i]
                    while q[path[-1]] == 0:
                        path.append(next_cover[path[-1]])
                    def entry(j):
                        return P[j], L[j], q[j]
                    best = dict(lam=lam, D=D, start=entry(i),
                                path=list(map(entry, path)),
                                detectors=list(map(entry, sorted(detectors))))
                    if h == 0:
                        best["lines_excluding_start"] = [
                            (r, [entry(j) for j, p in enumerate(P)
                                 if j != i and keys[p][k] == keys[P[i]][k]])
                            for k, r in enumerate(roots)]
            stats["tops_needing_detection"] = int(stats["need_detection"] > 0)
            total.update(stats)
            by_a[a].update(stats)

print("totals", dict(sorted(total.items())))
print("lambda1: tops, pairs, zero, need_detection, misses")
for a, s in sorted(by_a.items()):
    print(a, *(s[k] for k in ("tops", "pairs", "zero", "need_detection", "misses")))
print("positive upward endpoint count -> number of eligible starts:", sorted(hist.items()))
print("minimum:", min(hist, default=None))
print("minimum example (entries are point, length, defect):", best)
print("first strictly rising edge (lambda, start, end):", first_rise)
```
