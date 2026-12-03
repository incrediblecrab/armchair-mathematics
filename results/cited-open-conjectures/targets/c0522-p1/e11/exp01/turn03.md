```python
from collections import Counter
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Can additional H-edges repair the six-ordinary-edge example from turn 2?
# First test necessary conditions for EVERY completion, without fixing
# particular positive witnesses or requiring minimum codegree at the root.
V = range(24)
E = list(combinations(V, 2))
O = range(4)
B = range(5, 12)
P, Q = (12, 13), (14, 15)
base = {(i,j) for i in range(5) for j in B if (i,j) != (4,5)}
base |= {(i,j) for i in O for j in (P if i < 2 else Q)}
base |= {(i,j) for i in P for j in Q}
base |= {(i,j) for i in range(6,11) for j in P+Q}
keep = set(combinations(O,2)) | {(4,5)}
full = (1 << 24) - 1
def mask(vertices):
    return sum(1 << i for i in vertices)
def verts(s):
    return [i for i in V if s >> i & 1]

pop = np.zeros(full+1, dtype=np.uint8)
for j in V:
    n = 1 << j
    pop[n:2*n] = 1 + pop[:n]
half = pop == 12
del pop

def counts(H):
    p = np.zeros(full+1, dtype=np.uint16)
    p[0] = 1
    for j in V:
        n = 1 << j
        for i in range(j):
            if (i,j) not in H:
                shape = (-1,2,1 << i)
                p[n:2*n].reshape(shape)[:,1,:] += p[:n].reshape(shape)[:,0,:]
    return p  # exact for all queried orders <= 12, since 11!! < 65536

p = counts(base)
initial = list(map(int, np.flatnonzero(half & (p == 0) & (p[::-1] != 0))))
assert len(initial) == 46
del p
pool = IDPool()
solver = Minisat22()
h = {e: pool.id() for e in E}
def clause(c, guard=None):
    solver.add_clause(c if guard is None else [-guard] + c)
def atmost(xs, k, guard=None):
    for c in CardEnc.atmost(xs, k, vpool=pool, encoding=EncType.seqcounter).clauses:
        clause(c, guard)
for e in base:
    clause([h[e]])
for e in keep:
    clause([-h[e]])
for i in V:
    known = sum(i in e for e in base)
    xs = [h[e] for e in E if i in e and e not in base and e not in keep]
    atmost(xs, 9-known)

def positive(s, guard=None):
    inc = {i: [] for i in verts(s)}
    for e in combinations(inc, 2):
        if e in base:
            continue
        m = pool.id()
        clause([-m,-h[e]], guard)
        for i in e:
            inc[i].append(m)
    for xs in inc.values():
        clause(xs, guard)
        if len(xs) > 1:
            atmost(xs, 1, guard)

def negative(s, guard=None):
    # Tutte certificate: barrier (label 0) and at most seven other groups.
    # Require >= |barrier|+2 odd groups; all edges between groups are in H.
    # Conversely a failing Tutte barrier has size <=5. Merge pairs of
    # excess odd components and all even components into the retained
    # |barrier|+2 odd groups, so seven labels suffice without loss.
    vs = sorted(verts(s), key=lambda i: (-sum(i in e for e in base), i))
    lab = [[pool.id() for c in range(8)] for i in vs]
    for i, row in enumerate(lab):
        clause(row, guard)
        for a,b in combinations(row,2):
            clause([-a,-b], guard)
        for c in range(2,8):
            clause([-row[c]] + [r[c-1] for r in lab[:i]], guard)
    for i,j in combinations(range(12),2):
        e = tuple(sorted((vs[i],vs[j])))
        if e not in base:
            for c in range(1,8):
                clause([-lab[i][c],lab[j][c],lab[j][0],h[e]], guard)
    odd = []
    for c in range(1,8):
        x = lab[0][c]
        for row in lab[1:]:
            y, z = row[c], pool.id()
            for a in (0,1):
                for b in (0,1):
                    clause([(-x if a else x), (-y if b else y),
                            (z if a^b else -z)], guard)
            x = z
        odd.append(x)
    # #even (including unused labels) + #barrier <= 5.
    atmost([-x for x in odd] + [r[0] for r in lab], 5, guard)

for s in initial:
    negative(full ^ s)
print("mandatory bad complements encoded:", len(initial), flush=True)
start = monotonic()
def solve(label, seconds):
    seconds = min(seconds, 225-(monotonic()-start))
    if seconds <= 0:
        return None
    t = Timer(seconds, solver.interrupt)
    t.start()
    try:
        ans = solver.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        solver.clear_interrupt()
    print(label, {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[ans],
          "variables", pool.top, "cumulative conflicts",
          solver.accum_stats()["conflicts"], flush=True)
    return ans

ans = solve("Necessary 46-complement repair test:", 90)
if ans:
    witness = {(4,5):4095}
    for i,j in combinations(O,2):
        if (i < 2) == (j < 2):
            witness[i,j] = mask((i,j,*B,*(P if i < 2 else Q),16))
        else:
            witness[i,j] = mask((i,j,*range(5,11),*P,*Q))
    for s in set(witness.values()):
        positive(s)
        positive(full ^ s)
    seen = set(initial)
    for rnd in range(24):
        ans = solve("Retain all seven specified witnesses, refinement %d:" % rnd, 70)
        if not ans:
            break
        model = {v for v in solver.get_model() if v > 0}
        H = {e for e in E if h[e] in model}
        p = counts(H)
        for (i,j),s in witness.items():
            assert p[s] == p[s ^ (1<<i) ^ (1<<j)] > 0 and p[full ^ s] > 0
        assert all(not p[full ^ s] for s in initial)
        failures = np.flatnonzero(half & (p == 0) & (p[::-1] != 0))
        print("degree-bounded completion: added H edges", len(H-base),
              "bad halves", np.count_nonzero(half & (p == 0)),
              "directed closure failures", len(failures), flush=True)
        if not len(failures):
            N = [mask(j for j in V if tuple(sorted((i,j))) in H) for i in V]
            G = set(E)-H
            print("H adjacency masks, vertices 0..23:", [hex(n) for n in N])
            print("delta(G), minimum codegree, root codegree:",
                  23-max(n.bit_count() for n in N),
                  min((N[i]&N[j]).bit_count() for i,j in G),
                  (N[4]&N[5]).bit_count())
            eligible = half & (p != 0) & (p[::-1] != 0)
            hist = Counter()
            cert = []
            for i,j in sorted(G):
                shape = (-1,2,1 << (j-i-1),2,1 << i)
                a = p.reshape(shape)
                hit = eligible.reshape(shape)[:,1,:,1,:] & (a[:,1,:,1,:] == a[:,0,:,0,:])
                n = int(hit.sum())
                hist[n] += 1
                cert.append(n)
            print("forcing counts in lexicographic G-edge order:",cert)
            print("histogram:", sorted(hist.items()))
            break
        s = int(failures[0])
        print("first failure:", hex(s), int(p[s]), int(p[full ^ s]), flush=True)
        # Exact necessary closure implication, not a monotone block of this
        # model: another completion may instead make the failed half match.
        for at in np.linspace(0,len(failures)-1,min(10,len(failures)),dtype=int):
            s = int(failures[at])
            assert s not in seen
            seen.add(s)
            choice = pool.id()
            positive(s, choice)
            negative(full ^ s, -choice)
        del p
solver.delete()
```
