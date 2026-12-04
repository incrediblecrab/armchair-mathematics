```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# One formula for every profile, with an independent inside-out AP encoding.
start = monotonic()
V = range(35)
blocks = [range(i, i + 5) for i in range(0, 35, 5)]
cnf = []
nvar = 0

def new():
    global nvar
    nvar += 1
    return nvar

on = [new() for i in V]
pick = [new() for i in V]
red, blue = {}, {}
for B in blocks:
    cnf += [[on[B[0]]], [pick[i] for i in B]]
    for i in B:
        cnf.append([-pick[i], on[i]])
    for i, j in zip(B, B[1:]):
        cnf.append([-on[j], on[i]])
    for i, j in combinations(B, 2):
        blue[i, j] = on[j]
        cnf.append([-pick[i], -pick[j]])

# At most seven absent slots: every 28-vertex profile is included.
card = CardEnc.atmost(lits=[-v for v in on], bound=7, top_id=nvar,
                      encoding=EncType.seqcounter)
cnf.extend(card.clauses)
nvar = card.nv
for i, j in combinations(V, 2):
    gap = j//5 - i//5
    if gap in (1, 2):
        r, b = new(), new()
        red[i, j], blue[i, j] = r, b
        cnf += [[-on[i], -on[j], r, b], [-r, -b],
                [-r, on[i]], [-r, on[j]], [-b, on[i]], [-b, on[j]]]
        if gap == 1:
            cnf.append([-pick[i], -pick[j], r])

# A five-step path travels at most one block farther than its step count.
prev = red
for h in range(2, 6):
    cur = {}
    for i, j in combinations(V, 2):
        if i//5 > 1 or j//5 - i//5 not in (h, h+1):
            continue
        t = cur[i, j] = new()
        for u in range(i+1, j):
            if (i, u) in prev and (u, j) in red:
                cnf.append([-prev[i, u], -red[u, j], t])
    prev = cur
blue.update(prev)  # Forced blue closing edges. All gap-three/four edges are red.

# Grow the blue path c-d, e-c-d, b-e-c-d, f-b-e-c-d, a-f-b-e-c-d.
prev = blue
for h in range(3, 7):
    cur = {}
    for (i, j), b in blue.items():
        tails = {prev[x] for k in range(i+1, j)
                 if (x := ((i, k) if h % 2 else (k, j))) in prev}
        if tails:
            end = [] if h == 6 else [new()]
            if end:
                cur[i, j] = end[0]
            for t in sorted(tails):
                cnf.append(list(dict.fromkeys([-b, -t] + end)))
    prev = cur

dimacs = "p cnf %d %d\n" % (nvar, len(cnf)) + "".join(
    " ".join(map(str, c)) + " 0\n" for c in cnf)
print("global CNF", nvar, len(cnf), sha256(dimacs.encode()).hexdigest(), flush=True)
with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as s:
    s.conf_budget(300000)
    ans = s.solve_limited()
    print("Glucose result", ans, "stats", s.accum_stats(),
          "elapsed", round(monotonic()-start, 2), flush=True)
    if ans is True:
        raise AssertionError("Unexpected SAT; investigate before reporting")
    proof = s.get_proof() if ans is False else None

if proof is not None:
    # Ignore deletions: adding back deleted clauses preserves RUP.
    # The checker uses only unit propagation, not a second SAT search.
    adds = deletions = 0
    empty = False
    digest = sha256()
    with Solver(name="m22", bootstrap_with=cnf) as checker:
        for line in proof + ["0"]:
            if line.startswith("d "):
                deletions += 1
                continue
            nums = list(map(int, line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            ok, _ = checker.propagate(assumptions=[-v for v in c])
            assert not ok, ("non-RUP addition", adds+1, c)
            digest.update((" ".join(map(str, nums))+"\n").encode())
            adds += 1
            if not c:
                empty = True
                break
            checker.add_clause(c)
    assert empty
    print("verified empty clause; RUP additions", adds, "ignored deletions", deletions,
          "RUP SHA256", digest.hexdigest(), "elapsed", round(monotonic()-start, 2))
```
