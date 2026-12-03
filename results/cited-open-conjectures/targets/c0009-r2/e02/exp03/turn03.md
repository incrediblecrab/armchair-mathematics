```python
from itertools import combinations, pairwise
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

# Independently certify the seed-independent obstruction. Split each red
# seven-path into an outer two-edge piece, two joining edges, and an inner
# two-edge piece. No interval recurrence or biclique cutoff from run 2 is used.
n = 21
V = range(n)
edges = list(combinations(V, 2))
R = {e:i for i,e in enumerate(edges, 1)}  # positive = red
nv = len(edges)
def flag_layer():
    global nv
    layer = {}
    for e in edges:
        nv += 1
        layer[e] = nv
    return layer

OF, OR, IF, IR, B2 = [flag_layer() for _ in range(5)]
cnf = []
for a,b,c,d in combinations(V, 4):
    cnf.extend((
        [-R[a,d], -R[b,d], OF[b,c]],  # outer forward: a-d-b
        [-R[a,d], -R[a,c], OR[b,c]],  # outer reflected: d-a-c
        [-R[a,c], -R[b,c], IF[a,d]],  # inside (a,d]: a-c-b, c<d
        [-R[b,c], -R[b,d], IR[a,d]],  # inside [a,d): d-b-c, a<b
        [R[a,b], R[b,c], R[c,d], R[a,d]],
    ))
for i,j,k in combinations(V, 3):
    cnf.extend((
        [-OF[i,k], -R[i,k], -R[j,k], -IF[j,k]],
        [-OR[i,k], -R[i,k], -R[i,j], -IR[i,j]],
        [R[i,j], R[j,k], B2[i,k]],
        [R[i,k], R[j,k], -B2[i,j]],
        [R[i,j], R[i,k], -B2[j,k]],
    ))

# Check that the joins of the flags give precisely the forbidden embeddings.
outerF, outerR, innerF, innerR = ({e:[] for e in edges} for _ in range(4))
for a,b,c,d in combinations(V,4):
    outerF[b,c].append((a,d,b))
    outerR[b,c].append((d,a,c))
    innerF[a,d].append((a,c,b))
    innerR[a,d].append((d,b,c))
joins = [set(), set()]
for i,j,k in combinations(V,3):
    for o in outerF[i,k]:
        for u in innerF[j,k]:
            joins[0].add(o + (k,) + u)
    for o in outerR[i,k]:
        for u in innerR[i,j]:
            joins[1].add(o + (i,) + u)
for h,order in enumerate(((0,6,1,5,2,4,3), (6,0,5,1,4,2,3))):
    expected = {tuple(xs[t] for t in order) for xs in combinations(V,7)}
    assert joins[h] == expected
print("exact joined seven-paths", *(len(x) for x in joins),
      "four-cycle perimeters", len(list(combinations(V,4))), flush=True)
del joins, expected

walk = (0,20,1,19,2,18,3)
es = [R[min(a,b),max(a,b)] for a,b in pairwise(walk)]
cnf.append([-x for x in es])
start = monotonic()
def elapsed():
    return round(monotonic()-start, 2)

def certify(base):
    with Solver(name="g4", bootstrap_with=base, with_proof=True) as s:
        while monotonic()-start < 263:
            s.conf_budget(6000)
            res = s.solve_limited()
            if res is not None:
                break
        else:
            return ("search unfinished",)
        assert res is False
        proof = s.get_proof()
    # Reverse unit propagation with an independent MiniSat instance.
    # Ignoring deletions is sound: it only retains previously justified clauses.
    checked = 0
    digest = sha256()
    with Solver(name="m22", bootstrap_with=base) as v:
        for line in proof + ["0"]:
            if line.startswith("d"):
                continue
            nums = list(map(int, line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            consistent, _ = v.propagate(assumptions=[-x for x in c])
            assert not consistent, ("non-RUP addition", checked, c)
            digest.update((" ".join(map(str, nums))+"\n").encode())
            checked += 1
            if not c or not v.add_clause(c, no_return=False):
                return ("RUP verified", checked, digest.hexdigest())
            if checked % 1024 == 0 and monotonic()-start > 268:
                return ("replay unfinished", checked)
    raise AssertionError("no contradiction")

# A verified contradiction under the first k red units proves the corresponding
# prefix blocker. The last case has no units and certifies the unrestricted K21.
print("base variables", nv, "clauses", len(cnf), flush=True)
for k in reversed(range(6)):
    result = certify(cnf + [[e] for e in es[:k]])
    print("red prefix length", k, result, "elapsed", elapsed(), flush=True)
    if result[0] != "RUP verified":
        break
    cnf.append([-e for e in es[:k]])
else:
    print("Unrestricted K21 UNSAT independently certified; all repair budgets excluded.")
```
