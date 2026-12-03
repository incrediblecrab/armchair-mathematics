```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
from threading import Timer
from pysat.solvers import Cadical195

start = monotonic()
w = (1, 1, 1, 2, 3, 1, 1, 1, 2, 4)
A, B = range(5), range(5, 10)
V = range(10)
bits = lambda m: [i for i in V if m >> i & 1]
wt = [sum(w[i] for i in bits(m)) for m in range(1024)]
E = [(i, j) for i in V for j in V if (i < 5) != (j < 5)]
eid = {e: k + 1 for k, e in enumerate(E)}
top = len(E)
cnf = []

def new():
    global top
    top += 1
    return top

def verify(edges, details):
    bags, n = [], 0
    for size in w:
        bags.append(range(n, n + size))
        n += size
    arcs = [(x, y) for i, j in edges for x in bags[i] for y in bags[j]]
    out, inc = [0]*n, [0]*n
    for x, y in arcs:
        out[x] |= 1 << y
        inc[y] |= 1 << x
    full = (1 << n) - 1
    cuts = [(s, full ^ sum(1 << x for x in s))
            for k in range(4) for s in combinations(range(n), k)]

    def reach(adj, seed, live):
        seen = todo = seed
        while todo:
            b = todo & -todo
            todo ^= b
            nxt = adj[b.bit_length()-1] & live & ~seen
            todo |= nxt
            seen |= nxt
        return seen

    for s, live in cuts:
        b = live & -live
        assert reach(out, b, live) == reach(inc, b, live) == live, s
    degrees = [(out[x].bit_count(), inc[x].bit_count()) for x in range(n)]
    witnesses = {}
    for x, y in arcs:
        target = 1 << y
        endpoints = (1 << x) | target
        out[x] ^= target
        for s, live in cuts:
            if (live & endpoints) == endpoints and not reach(out, 1 << x, live) & target:
                witnesses[x, y] = s
                break
        out[x] |= target
        assert (x, y) in witnesses, ("dispensable individual arc", x, y)
    print("expanded:", len(cuts), "strong deletions;", len(witnesses), "/", len(arcs),
          "individual arcs certified; degree histogram", sorted(Counter(degrees).items()),
          flush=True)
    if details:
        print("outgoing bag lists (bags 0..9):",
              [sorted(j for i, j in edges if i == u) for u in V])
        print("individual-arc separators for first copies of ordered bags "
              "(expanded vertices numbered consecutively from 0):",
              [(i, j, witnesses[bags[i].start, bags[j].start]) for i, j in sorted(edges)],
              flush=True)
    return degrees.count((4, 4))

cycle = ((0, 4), (9,), (1, 2, 3), (5, 6, 7, 8))
control = {(i, j) for t in range(4) for i in cycle[t] for j in cycle[(t+1) % 4]}
print("control", flush=True)
assert verify(control, False) == 9

ho = [new() for _ in V]
hi = [new() for _ in V]
low = [new() for _ in V]
for i in V:
    opp = list(B if i < 5 else A)
    for h, row in ((ho[i], [eid[i, j] for j in opp]),
                   (hi[i], [eid[j, i] for j in opp])):
        for mask in range(32):
            d = sum(w[j] for t, j in enumerate(opp) if mask >> t & 1)
            outside = [a for t, a in enumerate(row) if not (mask >> t & 1)]
            inside = [-a for t, a in enumerate(row) if mask >> t & 1]
            if d < 4:
                cnf.append(outside)
            elif d == 4:
                cnf.append([-h] + outside)
            else:
                cnf.append([h] + inside)
    cnf.extend(([-low[i], -ho[i]], [-low[i], -hi[i]], [low[i], ho[i], hi[i]]))

# In a heavy-arc witness L,S,R for x->y, a twin x' of x cannot be in L.
# It cannot be in R: x has another surviving out-neighbor z in L, and a
# simple z->x path in D-S stays in L until x. Its last arc also goes to x'.
# If x' is in S, replace it in S by y and put x' in L. No arc now goes
# to R-{y}, which is nonempty since y has indegree >=5. Contradiction.
# Reversal rules out a twin of y as well.
for (i, j), e in eid.items():
    if max(w[i], w[j]) > 1:
        cnf.append([-e, -ho[i], -hi[j]])

# A lexicographically least forward matrix in its orbit is sorted on both
# singleton rows and singleton columns; the reverse matrix is not sorted.
patterns = list(product((0, 1), repeat=5))
def lexle(a, b):
    for k, p in enumerate(patterns):
        for q in patterns[:k]:
            cnf.append([(-x if v else x) for x, v in zip(a+b, p+q)])
for i in (0, 1):
    lexle([eid[i, j] for j in B], [eid[i+1, j] for j in B])
for j in (5, 6):
    lexle([eid[i, j] for i in A], [eid[i, j+1] for i in A])

# Every intact nontrivial zero cut must meet both shores on both sides,
# by the semidegree bound. Neither side can contain more than |shore|-4
# vertices of a shore. The same bounds hold for a heavy unique crossing:
# the exceptional tail and head have semidegree at least 5 in that direction.
strong = set()
options = defaultdict(lambda: defaultdict(set))
singles = {e for (i, j), e in eid.items() if w[i] == w[j] == 1}
for S in range(1024):
    if wt[S] > 3:
        continue
    live = 1023 ^ S
    L = (live-1) & live
    while L:
        R = live ^ L
        la, lb, ra, rb = L & 31, L & 992, R & 31, R & 992
        if (0 < wt[la] <= 4 and 0 < wt[ra] <= 4 and
                0 < wt[lb] <= 5 and 0 < wt[rb] <= 5):
            f = tuple(eid[i, j] for i in bits(la) for j in bits(rb))
            b = tuple(eid[i, j] for i in bits(lb) for j in bits(ra))
            strong.add(tuple(sorted(f+b)))
            # With singleton endpoints, partial deletions of other bags can
            # be restored to the side of their surviving copies. Enumerate
            # every whole-bag separator of weight <=3, not just weight 3.
            for own, other in ((f, b), (b, f)):
                for e in own:
                    if e in singles:
                        options[e][tuple(x for x in own if x != e)].add(other)
        L = (L-1) & live
cnf.extend(map(list, sorted(strong)))

# A heavy block must select a partition in which its one individual arc
# is the only crossing. Factor the two directions of the crossing cut.
empty = {}
def blank(rect):
    if rect not in empty:
        h = empty[rect] = new()
        cnf.extend([[-h, -x] for x in rect])
    return empty[rect]

for i, j in E:
    e = eid[i, j]
    if e not in singles:
        continue
    choices = []
    for own, others in sorted(options[e].items()):
        z = new()
        choices.append(z)
        cnf.append([-z, blank(own)])
        cnf.append([-z] + [blank(t) for t in sorted(others)])
    cnf.append([-e, -ho[i], -hi[j]] + choices)

# Exact weighted objective; each bound excludes its minimal overweight sets.
gate = [new() for _ in range(10)]
for bound, g in enumerate(gate):
    for m in range(1, 1024):
        if wt[m] > bound and all(wt[m] - w[i] <= bound for i in bits(m)):
            cnf.append([-g] + [-low[i] for i in bits(m)])

print("CNF:", top, "variables,", len(cnf), "clauses,", len(strong),
      "distinct connectivity cuts;", round(monotonic()-start, 2), "s", flush=True)
with Cadical195(bootstrap_with=cnf) as solver:
    assert solver.solve(assumptions=[eid[e] if e in control else -eid[e] for e in E]
                        + [gate[9]])
    for bound in range(10):
        remaining = max(1, 265 - (monotonic()-start))
        timer = Timer(remaining, solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = solver.solve_limited(assumptions=[gate[bound]], expect_interrupt=True)
        finally:
            timer.cancel()
        print("cost <=", bound, {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[ans],
              "elapsed", round(monotonic()-start, 2), flush=True)
        if ans is None:
            break
        if ans:
            model = set(solver.get_model())
            edges = {e for e in E if eid[e] in model}
            cost = verify(edges, True)
            assert cost == bound
            print("EXACT FAMILY OPTIMUM", cost, flush=True)
            break
```
