```python
from itertools import combinations, product, pairwise
from collections import Counter
from pysat.solvers import Solver

V = range(28)
pairs = list(combinations(V, 2))
quads = list(combinations(V, 4))

def mixes(r, a, b):
    for slots in combinations(range(a + b), a):
        yield tuple(r if i in slots else r + 1 for i in range(a + b))

def words(batch):
    if batch == 1:
        middle = tuple(r for r in range(3, 9) for _ in range(3))
        for left, right in product(mixes(1, 2, 3), mixes(9, 3, 2)):
            yield left + middle + right
    else:
        for left, right in product(mixes(2, 3, 3), mixes(7, 3, 3)):
            yield (1,)*3 + left + (4,)*3 + (5,) + (6,)*3 + right + (9,)*3 + (10,)*3

def certify_unsat(positive, negative):
    # A positive clause needs a blue edge; a negative clause needs a red edge.
    def mask(c):
        return sum(1 << (x-1) for x in set(c))
    P = [mask(c) for c in positive]
    N = [mask(c) for c in negative]
    def branch(blue, red):
        while True:
            p = [m & ~red for m in P if not m & blue]
            n = [m & ~blue for m in N if not m & red]
            if 0 in p or 0 in n:
                return 1
            if not p or not n:
                raise AssertionError("independent checker found a feasible assignment")
            b = r = 0
            for m in p:
                if m & (m-1) == 0:
                    b |= m
            for m in n:
                if m & (m-1) == 0:
                    r |= m
            if b & r:
                return 1
            if not (b or r):
                break
            blue |= b
            red |= r
        m = min(p+n, key=int.bit_count)
        bit = m & -m
        return branch(blue | bit, red) + branch(blue, red | bit)
    return branch(0, 0)

def verify_candidate(w, e, model):
    B = [[False]*28 for _ in V]
    for i, j in pairs:
        B[i][j] = B[j][i] = e[i][j] == -1 or e[i][j] in model
    r0 = sum(not (B[i][l] or B[l][j] or B[j][k]) for i,j,k,l in quads)
    r1 = sum(not (B[l][i] or B[i][k] or B[k][j]) for i,j,k,l in quads)
    cycles = 0
    for s in V:
        counts = [int(j == s) for j in V]
        for _ in range(9):
            counts = [sum(counts[i] for i in range(j) if B[i][j]) for j in V]
        cycles += sum(counts[j] for j in range(s+1, 28) if B[s][j])
    ranks = []
    for j in V:
        ranks.append(1 + max((ranks[i] for i in range(j) if B[i][j]), default=0))
    print("CANDIDATE word:", w, "actual ranks:", ranks)
    print("red masks hex, bit i of mask j for i<j:",
          " ".join(format(sum(1 << i for i in range(j) if not B[i][j]), "x") for j in V))
    print("red edges, ordinary red, reflected red, blue ten-perimeters, height:",
          sum(not B[i][j] for i,j in pairs), r0, r1, cycles, max(ranks), flush=True)
    assert (r0, r1, cycles, max(ranks)) == (0, 0, 0, 10)

def test(w):
    # 0 = fixed red; -1 = fixed blue; positive ID = free, true for blue.
    e = [[0]*28 for _ in V]
    nv = 0
    for i,j in pairs:
        if w[j] == w[i]+1 or (w[i], w[j]) == (1,10):
            nv += 1
            e[i][j] = nv
        elif w[i] < w[j]:
            e[i][j] = -1
    pos = set()
    for i,j,k,l in quads:
        outer, inner = e[i][l], e[j][k]
        if -1 in (outer, inner):
            continue
        for link in (e[j][l], e[i][k]):
            if link == -1:
                continue
            c = tuple(x for x in (outer, inner, link) if x)
            if not c:
                return "fixed red path", nv, 0, 0
            pos.add(tuple(sorted(c)))
    units = {c[0] for c in pos if len(c) == 1}
    layers = [[i for i in V if w[i] == r] for r in range(1,11)]

    def blue_witnesses(allowed):
        for s in layers[0]:
            ends = {s: (0, (s,))}
            for layer in layers[1:]:
                nxt = {}
                for v in layer:
                    options = [(cost + (e[u][v] not in units), path + (v,))
                               for u,(cost,path) in ends.items()
                               if u < v and e[u][v] in allowed]
                    if options:
                        nxt[v] = min(options)
                ends = nxt
            for v, (_, path) in ends.items():
                if e[s][v] in allowed:
                    assert tuple(w[i] for i in path) == tuple(range(1,11))
                    yield tuple(e[i][j] for i,j in pairwise(path)) + (e[s][v],)

    if next(blue_witnesses(units), None) is not None:
        return "red unit clauses force blue perimeter", nv, 1, 1

    neg = []
    with Solver(name="g4", bootstrap_with=sorted(pos)) as solver:
        while solver.solve():
            model = {x for x in solver.get_model() if x > 0}
            cuts = list(blue_witnesses(model))
            if not cuts:
                verify_candidate(w, e, model)
                return "SAT", nv, len(neg), 0
            for c in cuts:
                assert len(set(c)) == 10 and all(x > 0 for x in c)
                neg.append(c)
                solver.add_clause([-x for x in c])
    leaves = certify_unsat(pos, neg)
    return "independently checked UNSAT", nv, len(neg), leaves

for batch, expected in ((1,100), (2,400)):
    layouts = list(words(batch))
    assert len(set(layouts)) == len(layouts) == expected
    assert all(len(w) == 28 and set(w) == set(range(1,11)) for w in layouts)
    reasons, sizes = Counter(), []
    cuts = leaves = maxcuts = maxleaves = 0
    for w in layouts:
        reason, nv, nc, nl = test(w)
        reasons[reason] += 1
        sizes.append(nv)
        cuts += nc
        leaves += nl
        maxcuts, maxleaves = max(maxcuts,nc), max(maxleaves,nl)
        if reason == "SAT":
            break
    print("batch", batch, "outcomes", dict(reasons), "free edge range", (min(sizes),max(sizes)),
          "perimeter clauses total/max", (cuts,maxcuts),
          "unit/DPLL proof leaves total/max", (leaves,maxleaves), flush=True)
    if "SAT" in reasons:
        break
```
