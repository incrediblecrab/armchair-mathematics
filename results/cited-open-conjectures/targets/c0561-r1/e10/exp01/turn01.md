```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations, count
from math import comb
from threading import Timer
from pysat.solvers import Glucose4

edges = list(combinations(range(6), 2))
full = (1 << 17) - 1
layer = [a for a in range(full + 1) if a.bit_count() == 8]
actions = [
    [1 << edges.index(tuple(sorted((p[u], p[v])))) for u, v in edges]
    for p in permutations(range(6))
]
orb, reps, weights = {}, [], []
for s in layer:
    if s in orb:
        continue
    idx = [j for j in range(15) if (s >> j) & 1]
    pins = s & (3 << 15)
    members = {pins | sum(g[j] for j in idx) for g in actions}
    orb.update(dict.fromkeys(members, len(reps)))
    reps.append(s)
    weights.append(len(members))
n = len(reps)
assert n == 93 and len(orb) == sum(weights) == comb(17, 8)
print("orbit weights:", sorted(Counter(weights).items()))

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

conflicts, rows = set(), []
tagged = [(a, 1 << orb[a]) for a in layer]
for i, s in enumerate(reps):
    outside = full ^ s
    neighbors = {orb[outside ^ b] for b in bits(outside)}
    conflicts.update((min(i, j), max(i, j)) for j in neighbors)
    row = {}
    for a, tag in tagged:
        t = a & s
        k = min(t, s ^ t)
        row[k] = row.get(k, 0) | tag
    assert len(row) == 128
    assert row[0] == ((1 << i) | sum(1 << j for j in neighbors))
    rows.append(row)
print("disjoint orbit pairs:", len(conflicts),
      "self-conflicts:", sum(i == j for i, j in conflicts),
      "paired trace entries:", sum(map(len, rows)))

# An independent integer infeasibility certificate, not conditional on
# any unreplayed bound in the research log.
slacks = Counter()
for f in range(256):
    a = [u for u in range(8) if (f >> u) & 1]
    if any(u != v and (u & v) == u for u in a for v in a):
        continue
    h0 = int(bool(a))
    h1 = sum(len({u & (1 << j) for u in a}) == 2 for j in range(3))
    slacks[3*h0 + 2*h1 - 3*len(a)] += 1
assert min(slacks) == 0 and sum(slacks.values()) == 20
print("three-point antichain slack histogram:", sorted(slacks.items()))

# For any point x, keep F-members containing x and erase x, getting G.
# There is one member per complement pair, so |G|=|H|. If G shatters U,
# complementing the witnesses supplies every x-absent trace on U+{x}.
# Hence VC(G)<=6. Fix three of its 16 coordinates and sum the checked
# inequality over all exact outside fibers. The outside patterns whose
# fibers shatter X have VC <= 6-|X| by the union-shattering argument.
sauer = lambda m, d: sum(comb(m, j) for j in range(d + 1))
b0, b1 = sauer(13, 6), sauer(13, 5)
upper = b0 + 2*b1
target = comb(17, 7)//2 + 1
print("exact fiber certificate: 3|H| <= 3*%d + 2*3*%d = %d;"
      " |H| <= %d < %d" % (b0, b1, 3*upper, upper, target), flush=True)
assert upper < target

# Also solve the orbit formulation directly, WITHOUT adding the fiber bound.
fresh = count(n + 1).__next__
cnf = [[-i-1, -j-1] if i != j else [-i-1] for i, j in sorted(conflicts)]

@cache
def missing(q):
    if q.bit_count() == 1:
        return -q.bit_length()
    y = fresh()
    cnf.extend([[-y, -b.bit_length()] for b in bits(q)])
    return y

for row in rows:
    minimal = []
    for q in sorted(set(row.values()), key=lambda t: (t.bit_count(), t)):
        if not any((p & q) == p for p in minimal):
            minimal.append(q)
    cnf.append([missing(q) for q in minimal])

# Exact weighted-threshold decision diagram. Round residual thresholds
# only across gaps in the attainable subset sums of the remaining orbits.
order = sorted(range(n), key=weights.__getitem__)
reach = [1] * (n + 1)
for i in reversed(range(n)):
    w = weights[order[i]]
    reach[i] = reach[i+1] | (reach[i+1] << w)
true = fresh()
cnf.append([true])

def threshold(i, need):
    if need <= 0:
        return true
    candidates = reach[i] >> need
    if not candidates:
        return -true
    return gate(i, need + (candidates & -candidates).bit_length() - 1)

@cache
def gate(i, need):
    j = order[i]
    yes = threshold(i+1, need-weights[j])
    no = threshold(i+1, need)
    if yes == no:
        return yes
    if yes == true and no == -true:
        return j + 1
    z = fresh()
    cnf.extend([[-z, -j-1, yes], [-z, j+1, no]])
    return z

cnf.append([threshold(0, target)])
print("direct CNF clauses:", len(cnf), flush=True)
with Glucose4(bootstrap_with=cnf) as solver:
    timer = Timer(90, solver.interrupt)
    timer.start()
    try:
        answer = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("direct SAT result:", {False: "UNSAT", True: "SAT", None: "time limit"}[answer])
    if answer is True:
        model = set(solver.get_model())
        chosen = sum(1 << i for i in range(n) if i+1 in model)
        size = sum(weights[i] for i in range(n) if chosen & (1 << i))
        assert size >= target
        assert not any((chosen >> i) & (chosen >> j) & 1 for i, j in conflicts)
        witnesses = [next(t for t, q in row.items() if not (q & chosen)) for row in rows]
        print("selected representatives:", [s for i, s in enumerate(reps) if chosen & (1 << i)])
        print("test representatives and missing traces:", list(zip(reps, witnesses)))
```
