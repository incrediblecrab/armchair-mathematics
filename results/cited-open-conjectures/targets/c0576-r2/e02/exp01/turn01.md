```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import and_

E = frozenset(range(1,8))
L = tuple(map(frozenset, combinations(sorted(E),2)))
tri = sorted({frozenset((i,j,i^j)) for i,j in L},key=sorted)
planes = tri+[E-t for t in tri]
aut = [dict(zip(sorted(E),p)) for p in permutations(sorted(E))
       if all(frozenset(p[i-1] for i in t) in tri for t in tri)]
print("lines, planes, automorphisms:",len(L),len(planes),len(aut))
for T in (tri[0],E-tri[0]):
    inner = [l for l in L if l<=T]
    outer = [l for l in L if not l<=T]
    pencil = {k:{l:H for H in planes if k<=H for l in inner if l<=H} for k in outer}
    # A selected exterior pair has weight 2. A plane containing it and an
    # internal line l must have b_H >= 2+c_l, even when they are disjoint.
    # This forces the unique increment 2 over l by the [l,E] inequality.
    forb = {k:set() for k in outer}
    for k,j in combinations(outer,2):
        if (k&j&T or any(j<=H and k<=H and len(T&H)<2 for H in planes)
            or any(pencil[k][l]!=pencil[j][l] for l in pencil[k].keys() & pencil[j].keys())):
            forb[k].add(j)
            forb[j].add(k)
    group = [g for g in aut if frozenset(g[i] for i in T)==T]
    maps = [{k:outer.index(frozenset(g[i] for i in k)) for k in outer} for g in group]
    counts, orbits = Counter(), Counter()
    structure = Counter()
    def visit(selected,rest,common):
        n = len(selected)
        counts[n]+=1
        mask=sum(1<<outer.index(k) for k in selected)
        if all(mask<=sum(1<<m[k] for k in selected) for m in maps):
            orbits[n]+=1
            structure[(n,sum(k.isdisjoint(T) for k in selected),
                       len(set().union(*(pencil[k].keys() for k in selected))))]+=1
        for i,k in enumerate(rest):
            u=common if k&T else common&k
            if u:
                visit(selected+[k],[j for j in rest[i+1:] if j not in forb[k]],u)
    visit([],outer,E-T)
    print("T =",sorted(T),"support counts",dict(sorted(counts.items())),
          "symmetry orbits",dict(sorted(orbits.items())))
    print("orbit counts (support size, disjoint pairs, forced central marks):",
          sorted(structure.items()))
try:
    from pysat.solvers import Solver
    from pysat.pb import PBEnc
    with Solver(name='g4',bootstrap_with=[[1],[-1]]) as s:
        print("SAT and PB encoder ready:",not s.solve(),len(PBEnc.atmost([1,2],weights=[2,2],bound=2).clauses))
except (ImportError,AssertionError) as e:
    print("SAT/PB availability:",str(e))
```
