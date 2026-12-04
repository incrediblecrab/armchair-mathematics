```python
from fractions import Fraction as Q
from itertools import combinations
from pysat.solvers import Solver

# With L<3, a minimal sensitive block has size at most two. If there are
# at most two disjoint minimal pairs, a fractional matching of weight >2
# needs an odd cycle (a triangle or a 5-cycle). Check smaller restrictions
# of these patterns with two sensitive singleton coordinates.
def solve(p, components, lo, hi, radius):
    n=p
    edges=[]
    for shape,k in components:
        edges += [(n+j,n+j+1) for j in range(k-1)]
        if shape=='c':
            edges.append((n+k-1,n))
        n+=k
    V=[sum(1<<j for j in c) for d in range(min(n,radius)+1)
       for c in combinations(range(n),d)]
    ids={x:i+1 for i,x in enumerate(V)}
    with Solver(name='g4') as s:
        s.add_clause([-ids[0]])
        for i in range(n):
            s.add_clause([(1 if i<p else -1)*ids[1<<i]])
        for i,j in edges:
            s.add_clause([ids[(1<<i)|(1<<j)]])
        for x in V:
            up=[ids[x^(1<<i)] for i in range(n) if not x>>i&1 and x^(1<<i) in ids]
            dn=[ids[x^(1<<i)] for i in range(n) if x>>i&1]
            for sign,cu,cd in [(-1,Q(1),lo),(1,1/hi,Q(1))]:
                for d in range(len(dn)+1):
                    a=max(0,-((cd*d-3)//cu))
                    if a>len(up) or d and cu*a+cd*(d-1)>=3:
                        continue
                    for D in combinations(dn,d):
                        for A in combinations(up,a):
                            s.add_clause([-sign*ids[x]]+[sign*v for v in D+A])
        s.conf_budget(60000)
        return {False:'U',True:'S',None:'?'}[s.solve_limited()]

for p,parts in [(0,[('p',2)]*3),(2,[('p',3)]),(2,[('c',3)]),
                (2,[('p',4)]),(2,[('p',5)]),(2,[('c',5)]),
                (1,[('c',5)]),(0,[('c',3),('p',2)])]:
    n=p+sum(k for _,k in parts)
    print(p,parts,[(rad,''.join(solve(p,parts,lo,hi,rad)
                   for lo,hi in [(Q(0),Q(1)),(Q(1),Q(2))]))
                   for rad in range(2,n+1)],flush=True)
```
