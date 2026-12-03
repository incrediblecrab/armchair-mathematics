```python
from itertools import combinations, permutations
from collections import Counter
from math import prod
from pysat.formula import IDPool
from pysat.solvers import Solver

# Bits represent OMITTED single-contact types. Reversing the pair of
# triples interchanges i,j, so there are six such bits, not nine.
pairs = [(i, j) for i in range(3) for j in range(i, 3)]
def bit(i, j):
    return 1 << pairs.index(tuple(sorted((i, j))))

def conjugate(mask, p):
    return sum(bit(p[i], p[j]) for i, j in pairs if mask & bit(i, j))

orbits = {}
for mask in range(64):
    rep = min(conjugate(mask, p) for p in permutations(range(3)))
    orbits.setdefault(rep, []).append(mask)

def single_witness(mask):
    # Direct equality variables on 18 slots: a model is an equality
    # partition, with no arbitrary names for its blocks.
    pool = IDPool()
    def eq(a, b):
        return pool.id(tuple(sorted((a, b))))
    clauses = []
    for a, b, c in combinations(range(18), 3):
        x, y, z = eq(a,b), eq(a,c), eq(b,c)
        clauses.extend(([-x,-y,z], [-x,-z,y], [-y,-z,x]))
    for t in range(6):
        for i,j in combinations(range(3), 2):
            clauses.append([-eq(3*t+i, 3*t+j)])
    for a,b in combinations(range(6), 2):
        contacts = [(eq(3*a+i, 3*b+j), bool(mask & bit(i,j)))
                    for i in range(3) for j in range(3)]
        for (u,_), (v,_) in combinations(contacts, 2):
            clauses.append([-u,-v])
        if b == a+1:
            clauses.extend([-v] for v,omitted in contacts if omitted)
        else:
            clauses.append([v for v,omitted in contacts if omitted])
    with Solver(name='g3', bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = set(x for x in solver.get_model() if x > 0)
    roots = [next((u for u in range(v) if eq(u,v) in true), v)
             for v in range(18)]
    ids = {x:i for i,x in enumerate(sorted(set(roots)))}
    path = [tuple(ids[x] for x in roots[a:a+3]) for a in range(0,18,3)]
    assert len(set(path)) == 6 and all(len(set(t)) == 3 for t in path)
    for a,b in combinations(range(6), 2):
        m = [(i,j) for i in range(3) for j in range(3)
             if path[a][i] == path[b][j]]
        assert len(m) <= 1
        assert (not m or not (mask & bit(*m[0]))) == (b == a+1)
    return path

counts = Counter()
print("omitted-bit order:", pairs)
for mask, orbit in sorted(orbits.items()):
    d = [sum(bool(mask & bit(i,j)) for j in range(3)) for i in range(3)]
    starts = 6 * prod(d)  # safe starts for three fixed support-disjoint cops
    if not starts:
        counts["three cops dominate"] += len(orbit)
        continue
    path = single_witness(mask)
    status = "universal P6" if path else "needs higher contacts"
    counts[status] += len(orbit)
    print(f"omitted={mask:02x} orbit={len(orbit)} safe={starts} {status}",
          "" if path is None else path)
print("totals over all 64 single-contact masks:", dict(counts))
```
