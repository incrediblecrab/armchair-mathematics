```python
from itertools import combinations
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

n = 25
V = range(n)
edges = [(i,j) for i,j in combinations(V,2) if min(j-i,n-j+i) <= 4]
x = {e:i for i,e in enumerate(edges,1)}
assert len(x) == 100
cnf = []

# Positive variables mean red; a missing edge variable is constant false.
for i,j,k,l in combinations(V,4):
    for triple in (((i,l),(j,l),(j,k)), ((i,l),(i,k),(j,k))):
        if all(e in x for e in triple):
            cnf.append([-x[e] for e in triple])
assert len(cnf) == 380

# Independently encode the same cycle condition by increasing blue paths.
# p[s,k,t] is forced true whenever such a k-vertex path runs from s to t.
# Only create states with room for the remaining 9-k vertices.
p = {}
nv = 100
for s in range(n-8):
    for k in range(2,9):
        for t in range(s+k-1,n-(9-k)):
            nv += 1
            p[s,k,t] = nv
            if k == 2:
                cnf.append(([x[s,t]] if (s,t) in x else []) + [nv])
            else:
                for u in range(s+k-2,t):
                    cnf.append([-p[s,k-1,u],nv] + ([x[u,t]] if (u,t) in x else []))
    for t in range(s+8,n):
        for u in range(s+7,t):
            cnf.append([-p[s,8,u]] + [x[e] for e in ((u,t),(s,t)) if e in x])

def dimacs_line(c):
    return (" ".join(map(str, [*c,0])) + "\n").encode("ascii")

h = sha256()
for c in cnf:
    h.update(dimacs_line(c))
print("Independent reachability CNF: variables, clauses, clause SHA256:",
      nv,len(cnf),h.hexdigest(),flush=True)

with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
    solver.conf_budget(180000)
    status = solver.solve_limited()
    print("Glucose result, conflicts:",status,solver.accum_stats()["conflicts"],flush=True)
    if status is not False:
        print("No refutation obtained from this encoding.")
    else:
        proof = solver.get_proof()

if status is False:
    # Ignore deletions: retaining previously verified consequences is sound.
    # Accept an addition only when falsifying all its literals leads to a
    # unit-propagation conflict. The checker performs no SAT search.
    digest = sha256()
    additions = 0
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in [*proof,"0"]:
            words = line.split()
            if words[0] == "d":
                continue
            assert words[-1] == "0"
            c = list(map(int,words[:-1]))
            consistent,_ = checker.propagate(assumptions=[-lit for lit in c])
            assert not consistent, ("non-RUP addition", additions+1, c)
            digest.update(dimacs_line(c))
            additions += 1
            if not c:
                print("RUP refutation checked through empty clause; additions, SHA256:",
                      additions,digest.hexdigest(),flush=True)
                break
            checker.add_clause(c)
        else:
            raise AssertionError("no checked empty clause")
```
