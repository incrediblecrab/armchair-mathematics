```python
from itertools import combinations, pairwise
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
def elapsed():
    return round(monotonic() - start, 2)

edges = list(combinations(range(21), 2))
R, OF, OR, IF, IR, B2 = [
    {e: h*210+i for i,e in enumerate(edges, 1)} for h in range(6)
]
base = []
for a,b,c,d in combinations(range(21), 4):
    base.extend((
        [-R[a,d], -R[b,d], OF[b,c]],
        [-R[a,d], -R[a,c], OR[b,c]],
        [-R[a,c], -R[b,c], IF[a,d]],
        [-R[b,c], -R[b,d], IR[a,d]],
        [R[a,b], R[b,c], R[c,d], R[a,d]],
    ))
for i,j,k in combinations(range(21), 3):
    base.extend((
        [-OF[i,k], -R[i,k], -R[j,k], -IF[j,k]],
        [-OR[i,k], -R[i,k], -R[i,j], -IR[i,j]],
        [R[i,j], R[j,k], B2[i,k]],
        [R[i,k], R[j,k], -B2[i,j]],
        [R[i,j], R[i,k], -B2[j,k]],
    ))
es = [R[min(a,b), max(a,b)] for a,b in pairwise((0,20,1,19,2,18,3))]
for k in range(6,0,-1):
    base.append([-x for x in es[:k]])
def canonical(c):
    return (" ".join(map(str, [*c,0])) + "\n").encode()
assert sha256(b"".join(map(canonical,base))).hexdigest() == \
    "f4d8d268b6662c008466306cfd77a80a4855903de3d8d76545902fea4f85a49b"

with Solver(name="g4", bootstrap_with=base, with_proof=True) as s:
    status = None
    while status is None and elapsed() < 245:
        s.conf_budget(6000)
        status = s.solve_limited()
    if status is not False:
        print("Proof regeneration incomplete:", status, flush=True)
        raise SystemExit
    proof = s.get_proof()
print("Final-case proof regenerated", elapsed(), flush=True)

# The fast checker may forget clauses. The second checker never forgets
# any verified addition, even when the original prover deletes its reason.
fast = Solver(name="m22", bootstrap_with=base)
whole = Solver(name="m22", bootstrap_with=base)
live = {}
deleted = checked = rescues = skipped = 0
digest = sha256()

def finish(reason):
    print("FINAL CASE RUP VERIFIED:", reason, "verified additions", checked,
          "addition-stream SHA256", digest.hexdigest(),
          "full-database rescues", rescues, "unverified lines omitted", skipped,
          "elapsed", elapsed(), flush=True)
    raise SystemExit

def accept(c, text=None):
    global checked, rescues
    assumptions = [-x for x in c]
    if fast.propagate(assumptions=assumptions)[0]:
        if whole.propagate(assumptions=assumptions)[0]:
            return False
        rescues += 1
    checked += 1
    digest.update(canonical(c) if text is None else (text.strip()+"\n").encode())
    if not c:
        finish("empty clause")
    for checker in (whole, fast):
        if not checker.add_clause(c, no_return=False):
            finish("root unit-propagation contradiction after a verified clause")
    return True

for line in proof:
    if line.startswith("d"):
        key = tuple(sorted(map(int, line.split()[1:-1])))
        q = live.get(key, 0)
        if q == 1:
            del live[key]
            deleted += 1
        elif q > 1:
            live[key] = q-1
        continue
    nums = list(map(int, line.split()))
    assert nums.pop() == 0
    if accept(nums, line):
        key = tuple(sorted(nums))
        live[key] = live.get(key,0)+1
    else:
        # Never use an unjustified clause, even if the prover printed it.
        skipped += 1
        if skipped == 1:
            print("First omitted line after", checked, "verified additions:", nums,
                  "elapsed", elapsed(), flush=True)
    if deleted >= 24000:
        fast.delete()
        fast = Solver(name="m22", bootstrap_with=base)
        fast.append_formula(live.keys())
        deleted = 0
    if (checked+skipped) % 8192 == 0 and elapsed() >= 285:
        print("Replay incomplete:", checked, "verified additions", flush=True)
        raise SystemExit

accept([])
# If a non-RUP tail was omitted, seek a short replacement refutation
# using only clauses already checked, then check every new addition too.
print("Seeking replacement tail; omitted", skipped, "elapsed", elapsed(), flush=True)
with Solver(name="g3", bootstrap_with=base, with_proof=True) as tail:
    tail.append_formula(live.keys())
    status = None
    while status is None and elapsed() < 286:
        tail.conf_budget(1000)
        status = tail.solve_limited()
    if status is False:
        for line in tail.get_proof():
            if not line.startswith("d"):
                nums = list(map(int, line.split()))
                assert nums.pop() == 0
                accept(nums, line)
        accept([])
print("Independent final-case replay incomplete:", checked, "verified additions",
      "elapsed", elapsed(), flush=True)
```
