```python
from itertools import combinations
from fractions import Fraction as Q
from pysat.solvers import Solver

# For r in [lo,hi], every seeded table with L < K must obey
# a + lo*d < K at false inputs and a/hi + d < K at true inputs.
# If r > L, a false input cannot have a true predecessor, so the
# table is monotone. At a maximal false input its zero coordinates
# hit every sensitive block at zero and are all sensitive, giving F <= L.
def restriction(parts, lo, hi, K, radius):
    pos, singles, blocks = 0, [], []
    for c in parts:
        if c==1:
            singles.append(pos)
        elif c==2:
            blocks.append((pos,pos+1))
        else:
            blocks.extend((pos+i,pos+(i+1)%c) for i in range(c))
        pos+=c
    vs=[sum(1<<j for j in c) for d in range(min(radius,pos)+1)
        for c in combinations(range(pos),d)]
    ids={x:i+1 for i,x in enumerate(vs)}
    with Solver(name='g4') as s:
        s.add_clause([-ids[0]])
        for i in range(pos):
            s.add_clause([ids[1<<i] * (1 if i in singles else -1)])
        for i,j in blocks:
            s.add_clause([ids[(1<<i)|(1<<j)]])
        for x in vs:
            adds=[ids[x^(1<<i)] for i in range(pos)
                  if not x&(1<<i) and x^(1<<i) in ids]
            dels=[ids[x^(1<<i)] for i in range(pos) if x&(1<<i)]
            for y,ca,cd in [(0,Q(1),lo),(1,1/hi,Q(1))]:
                # Forbid the componentwise minimal violating (a,d) counts.
                for d in range(len(dels)+1):
                    a=max(0,-((cd*d-K)//ca))
                    if a>len(adds) or (d and ca*a+cd*(d-1)>=K):
                        continue
                    sign=1 if y else -1
                    for aa in combinations(adds,a):
                        for dd in combinations(dels,d):
                            s.add_clause([-sign*ids[x]]+[sign*v for v in aa+dd])
        s.conf_budget(30000)
        return {True:'SAT',False:'UNSAT',None:'limit'}[s.solve_limited()]

for parts in [(2,2,2),(3,3),(1,2,2),(1,1,2,2),(1,1,3),(1,3,3)]:
    print(parts,[(str(lo),str(hi),restriction(parts,lo,hi,Q(3),sum(parts)))
                 for lo,hi in [(Q(0),Q(1)),(Q(1),Q(3,2)),(Q(3,2),Q(2)),
                               (Q(2),Q(5,2)),(Q(5,2),Q(3))]],flush=True)
```
