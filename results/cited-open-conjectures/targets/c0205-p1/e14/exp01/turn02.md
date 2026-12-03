```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from pysat.solvers import Solver

V = range(12)
A, B = range(5), range(5, 12)
full = (1 << 12) - 1
def mask(vertices):
    return sum(1 << v for v in vertices)
live_sets = [full ^ mask(s) for k in range(3) for s in combinations(V, k)]
assert len(live_sets) == 79

def reach(rows, live):
    seen = todo = live & -live
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = rows[b.bit_length()-1] & live & ~seen
        todo |= fresh
        seen |= fresh
    return seen

def badcuts(rows):
    rev = [mask(i for i in V if rows[i] >> j & 1) for j in V]
    for live in live_sets:
        p = reach(rows, live)
        if p != live:
            yield p, live ^ p
        else:
            q = reach(rev, live)
            if q != live:
                yield live ^ q, q

# Independently verify the disjoint-slot premise from deletion checks, with
# neither Lemma 2.1 nor the aggregate inequality as an input constraint.
# Mark head 0, tails 1 and 2, and vertex 3 in the overlap of their X sides.
# Each other vertex has one of nine ordered pairs of colors (X,S,Y)^2.
# For each orbit, fill EVERY arc permitted by the two sole-crossing cuts:
# if this maximal digraph fails a deletion, all its subdigraphs fail it.
tested, strong = Counter(), Counter()
for t1, t2 in product((1, 2), repeat=2):
    for rest in combinations_with_replacement(range(9), 8):
        colors = (8, t1, 3*t2, 0) + rest
        c1, c2 = zip(*(divmod(c, 3) for c in colors))
        if c1.count(1) != 2 or c2.count(1) != 2:
            continue
        rows = [full ^ (1 << i) for i in V]
        for c, tail in ((c1, 1), (c2, 2)):
            y = mask(i for i in V if c[i] == 2)
            for i in V:
                if c[i] == 0:
                    rows[i] &= ~y
            rows[tail] |= 1
        for c, tail in ((c1, 1), (c2, 2)):
            y = mask(i for i in V if c[i] == 2)
            assert [(i, rows[i] & y) for i in V if c[i] == 0 and rows[i] & y] == [(tail, 1)]
        d = sum(r & 1 for r in rows)
        tested[d] += 1
        if next(badcuts(rows), None) is None:
            strong[d] += 1
print("Marked overlapping cuts, by common-head indegree:",
      {d: (tested[d], strong[d]) for d in sorted(tested)}, flush=True)
assert sum(tested[d] for d in tested if d >= 4) > 0
assert not any(strong[d] for d in tested if d >= 4)
# Reversing all arcs proves the identical check for common-tail Y slots.

# Nonvacuity controls: retain an explicit 11-edge heavy tree, the profile
# and all connectivity requirements; relax only heavy-arc criticality.
H = {(5+i, i) for i in A} | {(6+i, i) for i in A} | {(11, 2)}
I = [(i, j) for block in (A, B) for i in block for j in block if i != j]
z = {e: k for k, e in enumerate(I, 1)}

def control(name, F):
    fixed = H | set(F)
    with Solver(name="g3") as sat:
        def bounds(bits, lo, hi):
            for t in combinations(bits, len(bits)-lo+1):
                sat.add_clause(list(t))
            for t in combinations(bits, hi+1):
                sat.add_clause([-x for x in t])
        for i in A:
            row = [z[i,j] for j in A if i != j]
            col = [z[j,i] for j in A if i != j]
            k = 3 - sum(u == i for u,v in F)
            bounds(row, k, k)
            bounds(col, 4-sum(v == i for u,v in H), len(col))
        for j in B:
            row = [z[j,i] for i in B if i != j]
            col = [z[i,j] for i in B if i != j]
            k = 3 - sum(v == j for u,v in F)
            h = 4 - sum(u == j for u,v in H)
            bounds(col, k, k)
            bounds(row, h, h)
        while sat.solve():
            pos = set(sat.get_model())
            E = fixed | {e for e in I if z[e] in pos}
            rows = [mask(j for u,j in E if u == i) for i in V]
            cuts = set(badcuts(rows))
            if not cuts:
                assert len(E) == 43
                assert all(r.bit_count() == (3 if i in A else 4) for i,r in enumerate(rows))
                assert all(sum(r >> i & 1 for r in rows) >= (4 if i in A else 3) for i in V)
                print(name, "strong control: 79/79; outgoing masks", rows, flush=True)
                return
            for p,q in cuts:
                sat.add_clause([z[i,j] for i,j in I if p >> i & 1 and q >> j & 1])
        print(name, "no control on this fixed tree", flush=True)

control("4K2", [(0,5),(1,6),(2,7),(3,8)])
control("P4+K2", [(0,5),(1,5),(1,6),(2,7)])
control("P3(A)+2K2", [(0,5),(0,6),(1,7),(2,8)])
control("P3(B)+2K2", [(0,5),(1,5),(2,6),(3,7)])
```
