```python
from itertools import combinations, pairwise
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
def elapsed():
    return round(monotonic() - start, 2)

def instance(n):
    edges = list(combinations(range(n), 2))
    m = len(edges)
    R, OF, OR, IF, IR, B2 = [
        {e: h*m+i for i,e in enumerate(edges, 1)} for h in range(6)
    ]
    cnf = []
    for a,b,c,d in combinations(range(n), 4):
        cnf.extend((
            [-R[a,d], -R[b,d], OF[b,c]],
            [-R[a,d], -R[a,c], OR[b,c]],
            [-R[a,c], -R[b,c], IF[a,d]],
            [-R[b,c], -R[b,d], IR[a,d]],
            [R[a,b], R[b,c], R[c,d], R[a,d]],
        ))
    for i,j,k in combinations(range(n), 3):
        cnf.extend((
            [-OF[i,k], -R[i,k], -R[j,k], -IF[j,k]],
            [-OR[i,k], -R[i,k], -R[i,j], -IR[i,j]],
            [R[i,j], R[j,k], B2[i,k]],
            [R[i,k], R[j,k], -B2[i,j]],
            [R[i,j], R[i,k], -B2[j,k]],
        ))
    return R, cnf

# Supply an explicit lower certificate for the same pair if found.
r20, c20 = instance(20)
with Solver(name="cadical195", bootstrap_with=c20) as s:
    status = None
    while status is None and elapsed() < 8:
        s.conf_budget(4000)
        status = s.solve_limited()
    if status is True:
        model = set(s.get_model())
        blue = {e for e,x in r20.items() if -x in model}
        red = lambda i,j: (min(i,j), max(i,j)) not in blue
        counts = [0,0,0]
        for xs in combinations(range(20),7):
            for h, order in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
                counts[h] += all(red(xs[i],xs[j]) for i,j in pairwise(order))
        for a,b,c,d in combinations(range(20),4):
            counts[2] += {(a,b),(b,c),(c,d),(a,d)} <= blue
        assert counts == [0,0,0]
        print("K20 blue mask, lex pairs from bit 0:",
              hex(sum(1 << (r20[e]-1) for e in blue)),
              "blue edges", len(blue), "independent counts", counts, flush=True)
    else:
        print("K20 solver status", status, flush=True)

# Resume the certification of the last case, using exactly the base from
# run 3. Prefix blockers of lengths 5 through 1 were already RUP-verified.
R, base = instance(21)
es = [R[min(a,b),max(a,b)] for a,b in pairwise((0,20,1,19,2,18,3))]
for k in range(6,0,-1):
    base.append([-e for e in es[:k]])
def line_of(nums):
    return (" ".join(map(str, nums))+"\n").encode()
bh = sha256()
for c in base:
    bh.update(line_of(c+[0]))
print("final case base", len(base), "SHA256", bh.hexdigest(), flush=True)

with Solver(name="g4", bootstrap_with=base, with_proof=True) as s:
    status = None
    while status is None and elapsed() < 260:
        s.conf_budget(6000)
        status = s.solve_limited()
    if status is None:
        print("Final case proof search unfinished", flush=True)
        raise SystemExit
    assert status is False
    proof = s.get_proof()
proof.append("0")
print("final case UNSAT; additions available",
      sum(not x.startswith("d") for x in proof), "elapsed", elapsed(), flush=True)

# Rebuilding the verifier discards learned clauses deleted by the prover;
# it never introduces a clause that has not already passed the RUP check.
v = Solver(name="m22", bootstrap_with=base)
live = {}
digest = sha256()
checked = deleted = 0
for text in proof:
    if text.startswith("d"):
        key = tuple(sorted(map(int, text.split()[1:-1])))
        q = live.get(key, 0)
        if q == 1:
            del live[key]
            deleted += 1
        elif q > 1:
            live[key] = q-1
        continue
    nums = list(map(int, text.split()))
    assert nums[-1] == 0
    c = nums[:-1]
    consistent, _ = v.propagate(assumptions=[-x for x in c])
    assert not consistent, ("non-RUP clause", checked+1, c)
    checked += 1
    digest.update(line_of(nums))
    if not c or not v.add_clause(c, no_return=False):
        print("FINAL CASE RUP VERIFIED", checked, digest.hexdigest(),
              "elapsed", elapsed(), flush=True)
        break
    key = tuple(sorted(c))
    live[key] = live.get(key,0)+1
    if deleted >= 24000:
        v.delete()
        v = Solver(name="m22", bootstrap_with=base)
        v.append_formula(live.keys())
        deleted = 0
    if checked % 2048 == 0 and elapsed() >= 275:
        print("Verified prefix checkpoint:", checked, digest.hexdigest(),
              "elapsed", elapsed(), flush=True)
        break
v.delete()
```
