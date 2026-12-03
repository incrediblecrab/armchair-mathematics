```python
import sys
from pathlib import Path
from itertools import combinations
from collections import Counter
work = Path("/tmp/ap6ptr_dzfm40t0")
sys.path.insert(0, str(work))
from experiment import Formula, Solver, checked_rup

# Project each degree-six branch onto its ordered six blue neighbours.
# This is a relaxation: UNSAT excludes the branch, SAT does not solve it.
src = r'''
from itertools import combinations
from experiment import Formula, Solver, checked_rup

def projection(q, s, edge_count=None):
    # q = e(B) + e(A,B); s = number of B before the FIRST degree-six vertex x.
    F = Formula()
    B = tuple(range(6))
    P = list(combinations(B,2))
    R = {p:F.var() for p in P}  # red on B
    def red(i,j): return R[tuple(sorted((i,j)))]
    H = list(B)
    H.insert(s,6)  # vertex 6 represents x; all its edges to B are blue
    for a,b,c,d,e,f in combinations(H,6):
        F.add(*(red(i,j) for i,j in [(a,f),(b,f),(b,e),(c,e),(c,d)]
                if 6 not in (i,j)))
    for C in combinations(B,5):
        F.add(*(-red(i,j) for i,j in combinations(C,2)))
    if edge_count is not None:
        F.exact(R.values(),15-edge_count)
    # e(x+B) <= 4*7-10, hence e(B)<=12 and |R|>=3.
    hr = F.thresholds(R.values(),3)
    F.add(hr[3])
    # t_i = e(i,A) = red_degree_B(i) + [i<s] + z_i.
    # z_i is nonnegative by the first-anchor degree bounds.
    # Summation gives sum_i z_i + |R| = q-15-s.
    target = q-15-s
    if target < 3:
        F.add()
        return F,R
    Z = [[F.var() for _ in range(target-3)] for i in B]
    for row in Z:
        for i,j in zip(row,row[1:]): F.add(i,-j)
    F.exact(list(R.values())+sum(Z,[]),target)
    for k,cap in [(2,12),(3,5),(4,0)]:
        for C in combinations(B,k):
            # For a red clique C, common red neighbours in A and B
            # together are bounded by cap. The sum of t_i over C
            # upper-bounds the number of vertices in A seeing any blue.
            lits = [red(i,j) for i in C for j in B if i!=j]
            lits += [v for i in C for v in Z[i]]
            lits += [F.OR(*(-red(i,j) for i in C)) for j in B if j not in C]
            need = 18+(6-k)-cap-sum(i<s for i in C)
            antecedent = [-red(i,j) for i,j in combinations(C,2)]
            if need > len(lits): F.add(*antecedent)
            elif need>0: F.add(*antecedent,F.thresholds(lits,need)[need])
    return F,R

def certified(F):
    with Solver(name='g4', bootstrap_with=F.cl, with_proof=True) as sol:
        ans=sol.solve()
        if ans: return 'RELAXED-SAT'
        return ('RUP',checked_rup(F.cl,sol.get_proof()))
'''
(work/"projection.py").write_text(src)
from projection import projection, certified
for q in (26,25,24,23):
    print("q",q, "by number of blue neighbours before x:",flush=True)
    for s in range(7):
        F,R=projection(q,s)
        outcome=certified(F)
        if outcome=='RELAXED-SAT':
            # Get the complete feasible e(B) spectrum in this relaxation.
            # Every exclusion is independently RUP-checked, not just inferred
            # from an unsuccessful search.
            spectrum=[]
            for e in range(max(0,30+s-q),13):
                Fe,_=projection(q,s,e)
                ans=certified(Fe)
                spectrum.append((e,ans))
            print(s,spectrum,flush=True)
        else:
            print(s,outcome,flush=True)
```
