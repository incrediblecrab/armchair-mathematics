```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, count
from operator import or_
from pysat.solvers import Solver

Y = range(7)
F = 127
I = [tuple(i for i in Y if m >> i & 1) for m in range(128)]
small = [m for m in range(128) if m.bit_count() <= 2]
def union(xs):
    return reduce(or_, xs, 0)
def arc(i, j):
    return 1 + 7*i + j
def bounds(s, lits, lo, hi):
    for c in combinations(lits, hi + 1):
        s.add_clause([-v for v in c])
    for c in combinations(lits, len(lits) - lo + 1):
        s.add_clause(list(c))
def rows_of(s):
    model = set(s.get_model())
    return tuple(sum(1 << j for j in Y if j != i and arc(i, j) in model) for i in Y)

def direct_witness(rows, H, u, b):
    for T in small:
        if T >> u & 1:
            continue
        W = 1 << u
        while True:
            new = W | (union(rows[i] for i in I[W]) & ~T)
            if new == W:
                break
            W = new
        B = (H[u] ^ b) | union(H[i] for i in I[W] if i != u)
        if not (B & b) and T.bit_count() + B.bit_count() <= 2:
            return W, T, B
    return None

stats = defaultdict(Counter)
maxima = defaultdict(Counter)
survivors = []
best = -1
best_example = None
attachments = list(combinations_with_replacement(range(4), 4))
def pattern(a):
    return tuple(sorted(Counter(a).values(), reverse=True))
attachments.sort(key=lambda a: (pattern(a) != (2, 2), a))

for name, core in [('path', (3, 6, 12)), ('star', (3, 5, 9))]:
    for a in attachments:
        H = core + tuple(1 << j for j in a)
        heads = [union(H[i] for i in I[m]) for m in range(128)]
        need = [4 - h.bit_count() for h in H]
        E = [(i, 1 << j) for i in Y for j in range(4) if H[i] >> j & 1]
        assert len(E) == 10 and sum(need) == 18
        key = name, pattern(a)
        z = stats[key]
        z['cases'] += 1
        fresh = count(50).__next__
        with Solver(name='g4') as s:
            for i in Y:
                bounds(s, [arc(i, j) for j in Y if i != j], need[i], need[i])
            flags = []
            for u, b in E:
                flag = fresh()
                flags.append(flag)
                choices = []
                for W in range(1, 128):
                    if not (W >> u & 1):
                        continue
                    B = (H[u] ^ b) | heads[W ^ (1 << u)]
                    if B & b or B.bit_count() > 2:
                        continue
                    for T in small:
                        if W & T or T.bit_count() + B.bit_count() > 2:
                            continue
                        if any(need[i] > (W | T).bit_count() - 1 for i in I[W]):
                            continue
                        sel = fresh()
                        choices.append(sel)
                        for i in I[W]:
                            for j in I[F ^ (W | T)]:
                                s.add_clause([-sel, -arc(i, j)])
                s.add_clause([-flag] + choices)

            z['each_separately'] += int(all(s.solve([f]) for f in flags))
            leaves = [f for (u, b), f in zip(E, flags) if u >= 3]
            leaf_ok = s.solve(leaves)
            z['four_leaves_jointly'] += int(leaf_ok)
            if leaf_ok:
                rows = rows_of(s)
                assert all(direct_witness(rows, H, u, b) for u, b in E if u >= 3)
                if pattern(a) == (2, 2):
                    g = fresh()
                    s.add_clause([-g] + [-arc(i, j) for i in range(3, 7)
                                          for j in range(3, 7) if i != j])
                    z['leaves_force_bidirected_K4'] += int(not s.solve(leaves + [g]))
            all_ok = s.solve(flags)
            z['ten_jointly'] += int(all_ok)
            if all_ok:
                rows = rows_of(s)
                assert all(direct_witness(rows, H, u, b) for u, b in E)

            # Every nonempty W in Y must have at least three external out-neighbors
            # in D itself. At least one X vertex remains outside any two-deletion.
            for W in range(1, 128):
                budget = 2 - heads[W].bit_count()
                if budget < 0:
                    continue
                outside = I[F ^ W]
                for t in combinations(outside, min(budget, len(outside))):
                    s.add_clause([arc(i, j) for i in I[W] for j in outside if j not in t])
            z['four_leaves_after_cuts'] += int(s.solve(leaves))
            if s.solve(flags):
                z['ten_after_cuts'] += 1
                survivors.append((name, a, H, rows_of(s)))

            # Quantify the near miss without choosing a forward arc. A forward
            # matching permits exactly 2 or 3 internal predecessors at each Y head.
            for j in Y:
                bounds(s, [arc(i, j) for i in Y if i != j], 2, 3)
            optimum = -1
            if s.solve():
                lo, hi = 0, len(flags)
                while lo < hi:
                    r = (lo + hi + 1) // 2
                    g = fresh()
                    for c in combinations(flags, len(flags) - r + 1):
                        s.add_clause([-g, *c])
                    if s.solve([g]):
                        lo = r
                    else:
                        hi = r - 1
                optimum = lo
                if optimum > best:
                    g = fresh()
                    for c in combinations(flags, len(flags) - optimum + 1):
                        s.add_clause([-g, *c])
                    assert s.solve([g])
                    rows = rows_of(s)
                    witnesses = [(u, b.bit_length()-1, w) for u, b in E
                                 if (w := direct_witness(rows, H, u, b)) is not None]
                    assert len(witnesses) == optimum
                    assert all((union(rows[i] for i in I[W]) & ~W).bit_count()
                               + heads[W].bit_count() >= 3 for W in range(1, 128))
                    best = optimum
                    best_example = (name, a, H, rows, witnesses)
            maxima[key][optimum] += 1

cols = ('cases', 'each_separately', 'four_leaves_jointly', 'leaves_force_bidirected_K4',
        'ten_jointly', 'four_leaves_after_cuts', 'ten_after_cuts')
print('core / multiplicities:', *cols, '/ projected-maximum histogram')
for key, z in stats.items():
    print(key, *(z[c] for c in cols), '/', dict(sorted(maxima[key].items())))
print('TOTAL', *(sum(z[c] for z in stats.values()) for c in cols))
print('Survivors requiring forward placement:', survivors)
print('Best projection (core, leaf heads, heavy masks, Y-row masks, '
      'witnesses (Y-tail,X-head,(W_Y,T_Y,B_X))):', best_example)
```
