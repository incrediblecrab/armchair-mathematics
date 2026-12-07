```python
from itertools import combinations, product, islice
from collections import Counter
from functools import lru_cache, reduce
from operator import and_, or_
from math import prod
from time import monotonic
from pysat.solvers import Solver

patterns = ["0011", "0012", "0110", "0112", "0120", "0122", "0123"]
types = (3, 4, 63, 92, 99, 107, 115, 123, 124, 127)
def unrestricted(d):
    return 127 if d == 63 else d

def pattern(word):
    names = {}
    return "".join(str(names.setdefault(c, len(names))) for c in word)

def oracle(n, edges, four):
    m = len(edges)
    N = n + 2*m
    nbr = [[] for _ in range(n)]
    ports = []
    for i, (u, v) in enumerate(edges):
        a, b = n+2*i, n+2*i+1
        nbr[u].append(a)
        nbr[v].append(b)
        ports.append((a, b, u, v))
    assert all(len(row) == 3 for row in nbr)
    s = Solver(name="g4")
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def exactly_one(row):
        s.add_clause(row)
        for a, b in combinations(row, 2):
            s.add_clause([-a, -b])
    if four:
        col = [[var() for _ in range(4)] for _ in range(N)]
        for row in col:
            exactly_one(row)
        s.add_clause([col[0][0]])
    eqvars = {}
    def eq(i, j):
        i, j = sorted((i, j))
        if (i, j) not in eqvars:
            q = eqvars[i, j] = var()
            if four:
                for a, b in zip(col[i], col[j]):
                    s.add_clause([-a, -b, q])
                    s.add_clause([-q, -a, b])
        return eqvars[i, j]
    if not four:
        for i, j in combinations(range(N), 2):
            eq(i, j)
        for i, j, k in combinations(range(N), 3):
            a, b, c = eq(i,j), eq(j,k), eq(i,k)
            for x, y, z in ((a,b,c), (b,c,a), (c,a,b)):
                s.add_clause([-x, -y, z])
    for row in nbr:
        exactly_one([eq(i,j) for i,j in combinations(row, 2)])
    states = []
    for ends in ports:
        row = [var() for _ in patterns]
        exactly_one(row)
        states.append(row)
        for t, p in zip(row, patterns):
            for i, j in combinations(range(4), 2):
                q = eq(ends[i], ends[j])
                s.add_clause([-t, q if p[i] == p[j] else -q])
    @lru_cache(maxsize=32768)
    def solve(masks):
        if 0 in masks:
            return None
        assumptions = [-t for row, mask in zip(states, masks)
                       for j, t in enumerate(row) if not mask & (1 << j)]
        if not s.solve(assumptions=assumptions):
            return None
        pos = {i for i in s.get_model() if i > 0}
        if four:
            c = tuple(next(k for k,t in enumerate(row) if t in pos) for row in col)
        else:
            c = tuple(next((j for j in range(i) if eq(j,i) in pos), i)
                      for i in range(N))
        assert all(len({c[j] for j in row}) == 2 and
                   all(c[i] != c[j] for j in row) for i,row in enumerate(nbr))
        bits = tuple(1 << patterns.index(pattern(c[i] for i in ends)) for ends in ports)
        assert all(b & d for b,d in zip(bits, masks))
        return bits, c
    return solve, s

cores = [
    ("K4", 4, list(combinations(range(4), 2))),
    ("K33", 6, list(product(range(3), range(3,6)))),
    ("prism", 6, sorted([(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5)])),
]
# These disjoint classes each have a weakest member under mask containment.
groups = (tuple(d for d in types if d & 4), tuple(d for d in types if not d & 4))
assert [reduce(and_, g) for g in groups] == [4, 3]
start = monotonic()
for name, n, edges in cores:
    m = len(edges)
    four, s4 = oracle(n, edges, True)
    inf, si = oracle(n, edges, False)
    count = Counter()
    failed_binary = Counter()
    dead_sample = []
    pending = []
    def volume(box):
        return prod(map(len, box))
    for choices in product(range(2), repeat=m):
        box = tuple(groups[j] for j in choices)
        if four(tuple((4,3)[j] for j in choices)) is not None:
            count["four"] += volume(box)
        else:
            failed_binary[sum(choices)] += 1
            pending.append(box)
    print(name, "edges", edges, "binary cases", 2**m,
          "binary failures by number of mask-3 edges", dict(sorted(failed_binary.items())),
          "decorations already four-certified", count["four"], flush=True)

    def visit(box):
        count["boxes"] += 1
        if monotonic() - start > 260:
            print("time guard", name, dict(count), flush=True)
            raise SystemExit
        lo = tuple(reduce(and_, dom) for dom in box)
        if four(lo) is not None:
            count["four"] += volume(box)
            return
        hi = tuple(reduce(or_, dom) for dom in box)
        wit = four(hi)
        if wit is None:
            top = tuple(reduce(or_, map(unrestricted, dom)) for dom in box)
            uw = inf(top)
            if uw is not None:
                bits, colors = uw
                candidate = tuple(next(d for d in dom if unrestricted(d) & b)
                                  for dom,b in zip(box,bits))
                assert four(candidate) is None
                assert inf(tuple(map(unrestricted, candidate))) is not None
                print("SEPARATION", name, edges, "four-masks", candidate,
                      "unrestricted witness (x then paired y's)", colors, flush=True)
                raise SystemExit
            v = volume(box)
            count["impossible"] += v
            count["impossible_with_63"] += v - prod(sum(d != 63 for d in dom) for dom in box)
            dead_sample.extend(islice(product(*box), 12-len(dead_sample)))
            return
        bits, _ = wit
        good = [tuple(d for d in dom if d & b) for dom,b in zip(box,bits)]
        assert all(good)
        count["four"] += volume(good)
        # Split the complement by the first edge not accepting this witness.
        prefix = list(box)
        for i, dom in enumerate(box):
            bad = tuple(d for d in dom if not d & bits[i])
            if bad:
                prefix[i] = bad
                visit(tuple(prefix))
            prefix[i] = good[i]
    for box in pending:
        visit(box)
    assert count["four"] + count["impossible"] == len(types)**m
    print(name, "exact labelled counts", dict(count), "impossible sample", dead_sample,
          "elapsed seconds", round(monotonic()-start, 2), flush=True)
    s4.delete()
    si.delete()
```
