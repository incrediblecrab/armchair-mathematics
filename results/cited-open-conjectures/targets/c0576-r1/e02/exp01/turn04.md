```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def mask(s):
    return sum(1 << i for i in s)

E = range(8)
B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = sorted(Q+[mask(s) for s in combinations(E,3)
              if not any(mask(s)&q == mask(s) for q in Q)])
L = [mask(s) for s in combinations(E,2)]
inc = {l:[h for h in H if h&l == l] for l in L}
aut = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}:
        continue
    for flip in product(range(2),repeat=4):
        v = [pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append({m:mask(v[p] for p in E if m>>p&1) for m in H+L})

# Turn 3 leaves only three height-4 hyperplanes and >=9 height-3
# hyperplanes at a=7. Retest ALL 14 orbits of triples, not only the
# seven survivors. No positive-X or volume restriction is imposed.
orbits = []
for A in combinations(H,3):
    if any((h&j).bit_count()!=2 for h,j in combinations(A,2)):
        continue
    if (A[0]&A[1]&A[2]).bit_count()>=2:
        continue
    if min(tuple(sorted(g[h] for h in A)) for g in aut)==A:
        orbits.append(A)

intervals = []
for u in [0]+[1<<p for p in E]:
    rows = [s for s in H+L if s&u == u]
    mat = np.array([[int(bool((s^u)&(1<<p))) for s in rows]
                    for p in E if not (u>>p&1)],dtype=float)
    intervals.append((u,rows,mat))

def test(A,limit):
    pool = IDPool()
    bits = {s:[pool.id((s,t)) for t in range(1,1+(1 if s in L else 3))]
            for s in H+L if s not in A}
    group = [g for g in aut if {g[h] for h in A}==set(A)]
    memo = set()
    start = monotonic()
    with Solver(name='g4') as sat:
        def clause(c):
            sat.add_clause(c)
        def atmost(ids,k):
            if k<0:
                clause([])
            elif k==0:
                for v in set(ids):
                    clause([-v])
            elif k<len(ids):
                for cl in CardEnc.atmost(ids,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                    clause(cl)
        def packing(weights,capacity):
            key = (tuple(sorted(weights)),capacity)
            if key in memo:
                return
            memo.add(key)
            rhs = 7*capacity-4*sum(w for s,w in weights if s in A)
            ids = [v for s,w in weights if s not in A for v in bits[s] for _ in range(w)]
            atmost(ids,rhs)

        for vs in bits.values():
            for x,y in zip(vs,vs[1:]):
                clause([-y,x])
        tails = [bits[h][-1] for h in H if h not in A]
        atmost([-v for v in tails],len(tails)-9)

        for l,hs in inc.items():
            vs = [v for h in hs if h not in A for v in bits[h]]
            atmost(vs+[-bits[l][0]]*(len(hs)-1),
                   7+len(hs)-1-4*sum(h in A for h in hs))
        for h in H:
            if h in A:
                continue
            for p in E:
                if h>>p&1:
                    js = [bits[l][0] for l in L if h&l==l and l>>p&1]
                    for n in range(1,len(js)+1):
                        for C in combinations(js,n):
                            clause([-v for v in C]+[bits[h][n-1]])

        # Three tall demands with disjoint petals on any one interval
        # would require at least nine units out of seven.
        for u,rows,_ in intervals:
            for C in combinations([s for s in rows if s in H],3):
                if all(h&j==u for h,j in combinations(C,2)):
                    clause([-bits[h][-1] for h in C if h not in A])

        it = 0
        while monotonic()-start<limit:
            sat.conf_budget(30000)
            res = sat.solve_limited()
            if res is False:
                return "UNSAT",it,len(memo)
            if res is None:
                return "SAT conflict budget",it,len(memo)
            it += 1
            model = set(sat.get_model())
            c = {s:sum(v in model for v in vs) for s,vs in bits.items()}
            c.update({h:4 for h in A})
            learned = False
            for u,rows,mat in intervals:
                ix = [i for i,s in enumerate(rows) if c[s]]
                sub = mat[:,ix]
                demands = np.array([c[rows[i]] for i in ix])
                # Floating point only proposes a packing. No cut is used
                # until its capacity and violation are verified in Z.
                sol = linprog(-demands,A_ub=sub,b_ub=np.ones(len(mat)),
                              bounds=(0,None),method='highs')
                assert sol.success
                if -sol.fun<7.000001:
                    continue
                y = [Fraction(float(t)).limit_denominator(10000) for t in sol.x]
                d = lcm(*(t.denominator for t in y))
                weights = [(rows[i],int(d*t)) for i,t in zip(ix,y) if t>0]
                capacity = max(sum(w for s,w in weights if (s^u)>>p&1)
                               for p in E if not u>>p&1)
                assert all(w>0 for _,w in weights)
                assert sum(c[s]*w for s,w in weights)>7*capacity
                for g in group:
                    packing([(g[s],w) for s,w in weights],capacity)
                learned = True
            if not learned:
                return "outer survivor",it,sorted((s,v) for s,v in c.items() if v)
        return "time budget",it,len(memo)

print("a=7 height-4 triples:",len(orbits),flush=True)
summary = Counter()
for A in orbits:
    result = test(A,13)
    summary[result[0]] += 1
    print(A,*result,flush=True)
print("summary",dict(summary))
```
