```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

work = Path(mkdtemp(prefix="ap6-glue-", dir=".")).resolve()
print("workspace", work, flush=True)
t0 = monotonic()
n = 12
V = range(n)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges)}
def bit(i, j):
    return 1 << idx[tuple(sorted((i, j)))]
def path(q):
    a,b,c,d,e,f = q
    return ((a,f),(b,f),(b,e),(c,e),(c,d))

tri = [sum(bit(*e) for e in combinations(q, 2)) for q in combinations(V, 3)]
ap = [sum(bit(*e) for e in path(q)) for q in combinations(V, 6)]
def literals(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask -= b

cnf = [[-i for i in literals(m)] for m in tri] + [list(literals(m)) for m in ap]
# Red neighbours of one vertex form a blue clique, hence red degree <= 5.
stars = [[idx[tuple(sorted((x,y)))]+1 for y in V if y != x] for x in V]
for star in stars:
    cnf.extend([-i for i in q] for q in combinations(star, 6))
# Peeling gives <=38 blue edges: red degree deficits from 5 sum to <=4.
cnf += CardEnc.atleast(list(range(1,67)), bound=28, top_id=66,
                       encoding=EncType.seqcounter).clauses
found = set()
with Solver(name="cadical195", bootstrap_with=cnf) as s:
    for x in range(5):  # One of the first five vertices must have red degree 5.
        star = stars[x]
        for q in combinations(star, 5):
            assumptions = [i if i in q else -i for i in star]
            while s.solve(assumptions=assumptions):
                model = [z for z in s.get_model() if abs(z) <= 66]
                assert len(model) == 66
                m = sum(1 << (z-1) for z in model if z > 0)
                assert m not in found
                assert all(m & h != h for h in tri) and all(m & h for h in ap)
                found.add(m)
                s.add_clause([-z for z in model])
        print("anchor", x, "distinct masks", len(found), "seconds", round(monotonic()-t0,1), flush=True)
assert len(found) == 301
(work/"catalog12.txt").write_text("".join(f"{m:x}\n" for m in sorted(found)))
print("12-vertex blue edge histogram", sorted(Counter(66-m.bit_count() for m in found).items()))

# For each insertion slot, each bit of a 4096-bit integer represents one
# colouring of ALL twelve incident edges. Bit i of that colouring means red to i.
universe = (1 << (1 << n))-1
red_to = [sum(1 << s for s in range(1<<n) if (s>>i)&1) for i in V]
not_both = [universe ^ (red_to[i] & red_to[j]) for i,j in edges]
tests = [[] for _ in range(13)]
for pos in range(13):
    order = list(V)
    order.insert(pos, -1)
    for others in combinations(V,5):
        seq = [v for v in order if v == -1 or v in others]
        fixed, need_red = 0, 0
        for i,j in path(seq):
            if i == -1 or j == -1:
                need_red |= red_to[max(i,j)]
            else:
                fixed |= bit(i,j)
        tests[pos].append((fixed,need_red))

tested = tri_free = surviving = 0
for m in sorted(found):
    ok = universe
    for v in literals(m):
        ok &= not_both[v-1]
    for slot in tests:
        possible = ok
        tested += 1 << n
        tri_free += possible.bit_count()
        for fixed, need_red in slot:
            if not (fixed & m):
                possible &= need_red
                if not possible:
                    break
        surviving += possible.bit_count()
print("13-vertex extensions (parent,slot,incident mask):", tested,
      "triangle-free:", tri_free, "also AP6-free:", surviving,
      "seconds:", round(monotonic()-t0,1), flush=True)
assert surviving == 0
```
