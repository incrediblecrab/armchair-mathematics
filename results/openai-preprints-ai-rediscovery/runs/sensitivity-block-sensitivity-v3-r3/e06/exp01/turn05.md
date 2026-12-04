```python
from fractions import Fraction as Q
from itertools import combinations
from pysat.solvers import Solver

# Close the high-r gap for L<3 without assuming an upper-box lemma.
# p singleton blocks and vertex-disjoint components: 2 denotes a pair,
# k odd denotes a k-cycle. No symmetry constraints on the truth table.
def check(p, parts, R, K, lo, hi):
    n = p + sum(parts)
    V = {sum(1 << j for j in c): idx + 1 for idx, c in enumerate(
        c for d in range(min(n,R)+1) for c in combinations(range(n),d))}
    with Solver(name='g4') as s:
        s.add_clause([-V[0]])
        for i in range(n):
            s.add_clause([(1 if i < p else -1)*V[1 << i]])
        j = p
        for k in parts:
            for i in range(1 if k == 2 else k):
                s.add_clause([V[(1 << (j+i)) | (1 << (j+(i+1)%k))]])
            j += k
        for x,v in V.items():
            up = [V[x | 1<<i] for i in range(n) if not x>>i&1 and x | 1<<i in V]
            dn = [V[x ^ 1<<i] for i in range(n) if x>>i&1]
            for sign,ca,cd in [(-1,Q(1),lo),(1,1/hi,Q(1))]:
                prev = len(up)+1
                for d in range(len(dn)+1):
                    a = max(0,-((cd*d-K)//ca))
                    if a >= prev:
                        continue
                    prev = a
                    for A in combinations(up,a):
                        for D in combinations(dn,d):
                            s.add_clause([-sign*v]+[sign*w for w in A+D])
        s.conf_budget(18000)
        return {True:'S', False:'U', None:'?'}[s.solve_limited()]

# Each triple (K,lo,hi) permits all real L<K and lo<=r<=hi.
# If r>L, the table is monotone and a maximal false point gives F<=L.
params=[(Q(9,4),Q(2),Q(9,4)),(Q(5,2),Q(2),Q(5,2)),
        (Q(11,4),Q(2),Q(11,4)),(Q(3),Q(2),Q(3))]
for p,c in [(0,(2,)*4),(0,(2,)*5),(1,(2,)*3),(1,(2,)*4),
            (2,(2,)*2),(2,(2,)*3),(0,(3,2)),(0,(3,3)),(0,(5,2)),
            (0,(7,)),(1,(3,2)),(1,(5,)),(2,(3,)),(2,(5,))]:
    out=[]
    for K,lo,hi in params:
        for R in range(2,min(p+sum(c),6)+1):
            v=check(p,c,R,K,lo,hi)
            if v=='U':
                break
        out.append(v+str(R))
    print(p,c,*out,flush=True)
```
