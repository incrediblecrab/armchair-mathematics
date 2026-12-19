```python
from collections import Counter
from itertools import combinations, permutations, product
from time import monotonic
import random
import numpy as np
from pysat.solvers import Minicard

# Exhaustively check the local and summed inequalities on labeled small graphs.
def distinct_representatives(a, b, c):
    return (a and b and c and min((a | b).bit_count(), (a | c).bit_count(),
                                  (b | c).bit_count()) >= 2
            and (a | b | c).bit_count() >= 3)

for n in range(1, 5):
    free = maximum = 0
    for rows in product(range(1 << n), repeat=n):
        if any(distinct_representatives(a & b, b & c, c & a)
               for a, b, c in combinations(rows, 3)):
            continue
        free += 1
        e = sum(a.bit_count() for a in rows)
        maximum = max(maximum, e)
        for i, a in enumerate(rows):
            local = sum((a & b).bit_count() for j, b in enumerate(rows) if i != j)
            assert local <= 2 * (n - 1) + a.bit_count()
        assert (e - n)**2 <= n*n*(2*n - 1)
    print("C6-free: r, labeled count, maximum edges:", n, free, maximum)

# How many four-vertex paths are actually needed to cover all completable
# single-pivot patterns? A pattern is the four-bit outneighborhood of the pivot.
path_types = Counter()
orders = list(permutations(range(4)))
for bits in range(64):
    arc = np.zeros((4, 4), dtype=bool)
    for k, (a, b) in enumerate(combinations(range(4), 2)):
        arc[a, b] = bool(bits >> k & 1)
        arc[b, a] = not arc[a, b]
    covers = []
    for p in orders:
        if all(arc[a, b] for a, b in zip(p, p[1:])):
            covers.append({s for s in range(16) if s >> p[0] & 1 and not (s >> p[-1] & 1)})
    full = set.union(*covers)
    minimum = next(k for k in range(1, len(covers) + 1)
                   if any(set.union(*z) == full for z in combinations(covers, k)))
    path_types[len(covers), minimum] += 1
print("(Hamilton path count, minimum covering count):", sorted(path_types.items()))
for h in sorted({max(a for a, b in path_types), max(b for a, b in path_types)}):
    # 3r/(8h) > 1+sqrt(2r-1), with the sign checked before squaring.
    def margin(r):
        return (3*r - 8*h)**2 - (8*h)**2*(2*r - 1)
    first = next(r for r in range(3, 1000) if 3*r > 8*h and margin(r) > 0)
    print("path divisor, first r, adjacent integer margins:", h, first,
          margin(first - 1), margin(first))

# Unrestricted regular-orientation search. One Boolean per unordered cross
# edge, true if oriented from the smaller to the larger vertex.
r, n = 9, 45
edges = [(u, v) for u, v in combinations(range(n), 2) if u//r != v//r]
lit = np.zeros((n, n), dtype=int)
for k, (u, v) in enumerate(edges, 1):
    lit[u, v], lit[v, u] = k, -k

coords = np.indices((r,)*4).reshape(4, -1)
nt = r**4
U = (1 << nt) - 1
def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

same = [[pack(row == j) for j in range(r)] for row in coords]
disjoint = [U ^ (same[0][a] | same[1][b] | same[2][c] | same[3][d])
            for a, b, c, d in coords.T]
def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low

def choose_three(masks):
    i, j, k = sorted(range(3), key=lambda h: masks[h].bit_count())
    if not masks[i]:
        return None
    for a in members(masks[i]):
        possible = masks[k] & disjoint[a]
        if not possible:
            continue
        for b in members(masks[j] & disjoint[a]):
            choices = possible & disjoint[b]
            if choices:
                result = [None]*3
                result[i], result[j], result[k] = a, b, (choices & -choices).bit_length()-1
                return result
    return None

rng = random.Random(19052026)
def splices(A, pivot_class):
    other = [i for i in range(5) if i != pivot_class]
    V = np.array([rng.sample(range(i*r, (i+1)*r), r) for i in other])
    W = V[np.arange(4)[:, None], coords]
    directed = {(i, j): pack(A[W[i], W[j]]) for i, j in permutations(range(4), 2)}
    paths = [(p, directed[p[0], p[1]] & directed[p[1], p[2]] & directed[p[2], p[3]])
             for p in orders]
    piv = range(pivot_class*r, (pivot_class+1)*r)
    out = {x: [pack(A[x, row]) for row in W] for x in piv}
    catalog, available = {}, {}
    for x, y in combinations(piv, 2):
        start = [a & b for a, b in zip(out[x], out[y])]
        end = [U ^ (a | b) for a, b in zip(out[x], out[y])]
        variants = [(p, m & start[p[0]] & end[p[3]]) for p, m in paths]
        mask = 0
        for _, m in variants:
            mask |= m
        catalog[x, y], available[x, y] = variants, mask
    for x, y, z in combinations(piv, 3):
        pairs = [(x, y), (y, z), (x, z)]
        ts = choose_three([available[pair] for pair in pairs])
        if ts is None:
            continue
        cycle = []
        for pivot, pair, t in zip((x, y, z), pairs, ts):
            p = next(p for p, mask in catalog[pair] if mask >> t & 1)
            path = [int(W[i, t]) for i in p]
            assert all(A[v, path[0]] and A[path[-1], v] for v in pair)
            cycle.extend([pivot, *path])
        assert len(set(cycle)) == 15 and Counter(v//r for v in cycle) == dict.fromkeys(range(5), 3)
        assert all(A[u, v] for u, v in zip(cycle, cycle[1:] + cycle[:1]))
        yield cycle

def encode(A):
    return format(sum(int(A[u, v]) << k for k, (u, v) in enumerate(edges)), "0203x")

deadline = monotonic() + 210
models = clauses = 0
hist = Counter()
status = "model limit"
with Minicard() as solver:
    for row in lit:
        incident = [int(x) for x in row if x]
        solver.add_atmost(incident, 18)
        solver.add_atmost([-x for x in incident], 18)
    while models < 128:
        if monotonic() >= deadline:
            status = "time budget"
            break
        solver.conf_budget(12000)
        sat = solver.solve_limited()
        if sat is not True:
            status = "UNSAT" if sat is False else "conflict budget (unknown)"
            break
        positive = {x for x in solver.get_model() if x > 0}
        A = np.zeros((n, n), dtype=bool)
        for k, (u, v) in enumerate(edges, 1):
            A[u, v] = k in positive
            A[v, u] = k not in positive
        assert np.all(A.sum(0) == 18) and np.all(A.sum(1) == 18)
        blocks = set()
        successes = []
        for pc in range(5):
            count = 0
            for cyc in splices(A, pc):
                block = tuple(sorted(-int(lit[u, v]) for u, v in zip(cyc, cyc[1:] + cyc[:1])))
                assert len(set(map(abs, block))) == 15
                blocks.add(block)
                if models == pc == count == 0:
                    print("first regular host (edge bits, LSB first), verified cycle:", encode(A), cyc,
                          flush=True)
                count += 1
            successes.append(count)
        models += 1
        hist[sum(successes)] += 1
        if not blocks:
            print("SPLICE-FREE CANDIDATE, not a counterexample:", encode(A), flush=True)
            status = "needs independent all-cycle certification"
            break
        for block in sorted(blocks):
            solver.add_clause(list(block))
        clauses += len(blocks)
        if models in (1, 8, 32, 64):
            print("models, distinct blocking clauses, latest successes by class:",
                  models, clauses, successes, flush=True)
print("stop:", status, "regular hosts:", models, "15-arc clauses:", clauses,
      "histogram {successful pivot triples out of 420: hosts}:", sorted(hist.items()))
```
