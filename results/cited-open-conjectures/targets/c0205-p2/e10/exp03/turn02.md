```python
from collections import defaultdict
from itertools import product
from math import comb, prod
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

start = monotonic()
w = (1, 1, 1, 2, 3, 1, 1, 1, 2, 4)
E = ([(i, j) for i in range(5) for j in range(5, 10)] +
     [(i, j) for i in range(5, 10) for j in range(5)])
index = {e: k for k, e in enumerate(E)}

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

# Enumerate expanded partitions directly, allowing a bag to meet all three
# parts. Multiplicities count labeled partitions; no twin lemma is assumed.
def shore_states(weights):
    result = [defaultdict(int) for _ in range(4)]
    local = [[(s, l, n-s-l, comb(n, s)*comb(n-s, l))
              for s in range(min(3, n)+1) for l in range(n-s+1)]
             for n in weights]
    for parts in product(*local):
        s = sum(t[0] for t in parts)
        if s > 3:
            continue
        L, R, L1, R1 = (sum(1 << i for i, t in enumerate(parts) if f(t))
                         for f in (lambda t: t[1] > 0, lambda t: t[2] > 0,
                                   lambda t: t[1] == 1, lambda t: t[2] == 1))
        result[s][L, R, L1, R1] += prod(t[3] for t in parts)
    return result

left, right = shore_states(w[:5]), shore_states(w[5:])
rect = [[sum(c << (5*i) for i in indices(r)) for c in range(32)]
        for r in range(32)]
cuts = {}
total = 0
for s in range(4):
    for (a, b, a1, b1), n in left[s].items():
        for (c, d, c1, d1), m in right[3-s].items():
            if not (a or c) or not (b or d):
                continue
            C = rect[a][d] | (rect[c][b] << 25)
            P = rect[a1][d1] | (rect[c1][b1] << 25)
            # P records which blocks cross in just one INDIVIDUAL arc in
            # some partition with this same set C of crossing blocks.
            cuts[C] = cuts.get(C, 0) | P
            total += n*m

# Any smaller separator can be enlarged to three while keeping one vertex
# on each side (the two endpoints, for an arc witness).
assert total == comb(17, 3)*((1 << 14)-2) and 0 not in cuts
print("labeled (L,S,R) with |S|=3:", total,
      "distinct crossing-block sets:", len(cuts), flush=True)

def minimal(masks):
    keep = []
    for m in sorted(masks, key=lambda x: (x.bit_count(), x)):
        if not any((a & m) == a for a in keep):
            keep.append(m)
    return keep

strong = minimal(cuts)
row = [[index[i, j] for j in range(10) if (i, j) in index] for i in range(10)]
col = [[index[i, j] for i in range(10) if (i, j) in index] for j in range(10)]
opts = [set() for _ in E]

for C, P in cuts.items():
    if not P:
        continue
    # With all other crossing blocks forbidden, EVERY intact cut contained
    # in C must contain the selected block. Checking minimal cuts suffices.
    for a in strong:
        if a & C == a:
            P &= a
            if not P:
                break
    for k in indices(P):
        i, j = E[k]
        forbidden = C ^ (1 << k)
        dout = sum(w[E[t][1]] for t in row[i] if not forbidden >> t & 1)
        din = sum(w[E[t][0]] for t in col[j] if not forbidden >> t & 1)
        if min(dout, din) >= 5:
            opts[k].add(forbidden)
opts = [minimal(v) for v in opts]
possible = [E[k] for k, masks in enumerate(opts) if masks]
print("minimal intact cuts:", len(strong),
      "minimal heavy-witness masks:", sum(map(len, opts)),
      "potentially heavy blocks:", len(possible),
      "incident to a nonsingleton:", [e for e in possible if max(w[t] for t in e)>1],
      flush=True)

# Check the previous upper-bound object against the raw partition table.
lists = [[7,9], [6,7,9], [5,6,8], [7,9], [5,6,8],
         [0,1,2,3], [0,2,3], [1,4], [0,2,3], [1,4]]
U = sum(1 << index[i,j] for i, js in enumerate(lists) for j in js)
certified = 0
for C, P in cuts.items():
    present = C & U
    assert present
    if present & (present-1) == 0:
        certified |= present & P
assert certified == U
degrees = [(sum(w[E[t][1]] for t in row[i] if U >> t & 1),
            sum(w[E[t][0]] for t in col[i] if U >> t & 1)) for i in range(10)]
cost = sum(w[i] for i in range(10) if degrees[i] == (4,4))
print("upper bound:", cost, "bag degree pairs:", degrees,
      "certified individual arcs:", sum(w[i]*w[j] for i,j in map(E.__getitem__, indices(certified))),
      flush=True)

clauses = [[t+1 for t in indices(C)] for C in strong]
top = 50
def fresh():
    global top
    top += 1
    return top

ho, hi, low = ([fresh() for _ in w] for _ in range(3))
for i in range(10):
    for h, slots, ws in ((ho[i], row[i], [w[E[t][1]] for t in row[i]]),
                         (hi[i], col[i], [w[E[t][0]] for t in col[i]])):
        for mask in range(32):
            d = sum(ws[t] for t in indices(mask))
            clauses.append([-(v+1) if mask >> p & 1 else v+1 for p,v in enumerate(slots)]
                           + [h if d >= 5 else -h])
    clauses.extend(([-low[i], -ho[i]], [-low[i], -hi[i]], [low[i], ho[i], hi[i]]))

blank = {}
for k, (i,j) in enumerate(E):
    choices = []
    for F in opts[k]:
        if F not in blank:
            z = blank[F] = fresh()
            clauses.extend([[-z, -(t+1)] for t in indices(F)])
        choices.append(blank[F])
    # A nonheavy arc is certified by deleting its other three neighbors
    # at the low end. A heavy arc needs one of the enumerated witnesses.
    clauses.append([-(k+1), -ho[i], -hi[j]] + choices)

bound = fresh()
for mask in range(1, 1024):
    bagset = list(indices(mask))
    size = sum(w[i] for i in bagset)
    if size > 7 and all(size-w[i] <= 7 for i in bagset):
        clauses.append([-bound] + [-low[i] for i in bagset])

# No lex ordering or other symmetry restriction on the 50 decision bits.
with Glucose4(bootstrap_with=clauses) as solver:
    assert solver.solve(assumptions=[k+1 if U >> k & 1 else -(k+1) for k in range(50)])
    timer = Timer(max(1, 270-(monotonic()-start)), solver.interrupt)
    timer.daemon = True
    timer.start()
    try:
        ans = solver.solve_limited(assumptions=[bound], expect_interrupt=True)
    finally:
        timer.cancel()
    print("independent unrestricted-label check at cost <= 7:",
          {False:"UNSAT", True:"SAT", None:"UNKNOWN"}[ans],
          "elapsed", round(monotonic()-start, 2), flush=True)
    if ans is False and cost == 8:
        print("independently confirmed family optimum: 8")
```
