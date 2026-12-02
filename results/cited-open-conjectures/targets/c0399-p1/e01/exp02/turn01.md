```python
from collections import Counter
from fractions import Fraction as F
from random import Random

# Coordinate order: a1,a2,a3,a4,a5,c,u,v,w. Keep v and w separate.
V = range(9)
black, white = (0, 2, 4, 5), (1, 3, 6, 7, 8)
order = (black + white) * 10

def adjacency(edges):
    return [tuple(j for j in V if (i, j) in edges or (j, i) in edges) for i in V]

R = adjacency({(0,1), (1,2), (2,3), (3,4), (5,6), (5,7), (5,8)})
B = adjacency({(0,6), (6,4), (1,5), (5,3), (7,2), (2,8)})
for i in V:
    assert all((i in black) != (j in black) for j in R[i] + B[i])
    for j in V:
        assert sum(j in B[k] for k in R[i]) == sum(j in R[k] for k in B[i])

def interior(lo, hi):
    if lo is None:
        return F(0) if hi is None else hi - 1
    return lo + 1 if hi is None else (lo + hi) / 2

def scaled(b, d, s):
    return tuple(s.denominator*x + s.numerator*y for x, y in zip(b, d))

# Independent scalar replay: explicit sums, simultaneous updates within each color.
def replay(initial):
    x = list(initial)
    gaps, returns = [], []
    for t in range(1, 11):
        for color in (black, white):
            a1,a2,a3,a4,a5,c,u,v,w = x
            red  = (a2,a1+a3,a2+a4,a3+a5,a4,u+v+w,c,c,c)
            blue = (u,c,v+w,c,u,a2+a4,a1+a5,a3,a3)
            for k in color:
                gaps.append(red[k] - blue[k])
                x[k] = max(red[k], blue[k]) - x[k]
        if tuple(x) == initial:
            returns.append(t)
    return gaps, returns

directions = [(1,0,0,0,-1,0,0,0,0), (0,0,-1,0,0,1,0,0,0)]
rng = Random(251018031)
bases = [tuple(rng.sample(range(-997, 998), 9)) for _ in range(128)]
totals = [Counter(), Counter()]
stats = [Counter(), Counter()]
patterns, round_profiles = set(), set()
example = candidate = None

def sweep(b, d, direction):
    global example, candidate
    start = tuple(zip(b, d))  # (constant, slope) for each vertex
    work = [(0, None, None, start, 0)]
    walls = set()
    good = bad = 0
    while work:
        step, lo, hi, x, mask = work.pop()
        if step == len(order):
            assert x == start  # affine state return on this whole interval
            s = interior(lo, hi)
            initial = scaled(b, d, s)
            gaps, returns = replay(initial)
            assert 0 not in gaps and 10 in returns
            replay_mask = sum(1 << i for i, g in enumerate(gaps) if g > 0)
            assert replay_mask == mask
            counts = tuple(sum(g > 0 for g in gaps[i:i+9]) for i in range(0, 90, 9))
            total = sum(counts)
            good += 1
            totals[direction][total] += 1
            patterns.add(mask)
            round_profiles.add(counts)
            if (example is None and lo is not None and hi is not None) or (
                candidate is None and total != 54
            ):
                record = dict(base=b, direction=d, interval=(str(lo), str(hi)),
                              s=str(s), integer_labeling=initial, red_per_round=counts,
                              total=total, min_abs_gap=min(map(abs, gaps)), returns=returns)
                if example is None:
                    example = record
                if total != 54 and candidate is None:
                    candidate = dict(record, signed_gaps_by_round=[
                        gaps[i:i+9] for i in range(0, 90, 9)])
            continue

        k = order[step]
        r = tuple(sum(x[j][p] for j in R[k]) for p in (0, 1))
        z = tuple(sum(x[j][p] for j in B[k]) for p in (0, 1))
        c, m = r[0] - z[0], r[1] - z[1]
        if c == m == 0:
            assert 0 in replay(scaled(b, d, interior(lo, hi)))[0]
            bad += 1
            continue
        pieces = [(lo, hi)]
        if m:
            root = F(-c, m)
            if (lo is None or lo < root) and (hi is None or root < hi):
                walls.add(root)
                pieces = [(lo, root), (root, hi)]
        for left, right in pieces:
            s = interior(left, right)
            gap = c*s.denominator + m*s.numerator
            assert gap != 0
            winner = r if gap > 0 else z
            new = (winner[0] - x[k][0], winner[1] - x[k][1])
            work.append((step+1, left, right, x[:k] + (new,) + x[k+1:],
                         mask | ((1 << step) if gap > 0 else 0)))
    assert good + bad == len(walls) + 1
    assert all(0 in replay(scaled(b, d, wall))[0] for wall in walls)
    stats[direction].update(lines=1, generic_intervals=good,
                            tied_intervals=bad, tied_endpoints=len(walls))

for b in bases:
    for i, d in enumerate(directions):
        sweep(b, d, i)

for i, d in enumerate(directions):
    print("direction", d, dict(stats[i]), "red_total_histogram", dict(totals[i]))
print("distinct strict 90-mutation patterns", len(patterns))
print("distinct ten-round count profiles", len(round_profiles),
      "single-round range", (min(map(min, round_profiles)), max(map(max, round_profiles))))
print("example", example)
print("counterexample", candidate)
```
