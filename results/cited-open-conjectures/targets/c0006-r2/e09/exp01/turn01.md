```python
from pathlib import Path
import tempfile, sys, time
from math import comb

work = Path(tempfile.mkdtemp(prefix="mc4-ap9-two-rows-"))
src = work / "experiment.py"
src.write_text(r'''
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Solver

V = range(1,29)
S = range(3,29)
pairs = list(combinations(V,2))
E = {ab:i for i,ab in enumerate(pairs,1)}  # positive = red

class Encoding:
    def __init__(self):
        self.n = len(E)
        self.cnf = []
        self.add(-E[1,2])
        # Direct red clauses: suffix copies, then the two new rows.
        for a,b,c,d in combinations(S,4):
            self.add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
        for a,b,c in combinations(S,3):
            for u in (1,2):
                self.add(-E[u,a],-E[a,b],-E[b,c],-E[u,c])

        # Redundant diagonal propagation: a,c cannot have common red
        # neighbours both inside and outside the open interval (a,c).
        self.diag = {}
        for a,c in pairs:
            q = self.fresh()
            self.diag[a,c] = q
            for b in V:
                if b != a and b != c:
                    ab = E[tuple(sorted((a,b)))]
                    bc = E[tuple(sorted((b,c)))]
                    self.add(-ab,-bc,q if a<b<c else -q)

        # Even m: right-start anchored at b, minimum >= a.
        # Odd m: left-start anchored at a, maximum <= b.
        @lru_cache(None)
        def path(m,a,b):
            if b-a+1 < m:
                return False
            if m == 1:
                return True
            if m % 2:
                old,inner = path(m,a,b-1),path(m-1,a+1,b)
            else:
                old,inner = path(m,a+1,b),path(m-1,a,b-1)
            q = self.fresh()
            blue = -E[a,b]
            self.add(self.neg(old),q)
            self.add(-blue,self.neg(inner),q)
            self.add(-q,old,blue)
            self.add(-q,old,inner)
            self.add(-q,path(m-2,a,b) if m>=3 else True)
            return q
        self.h6 = {j:path(6,3,j) for j in S}
        self.h8 = {j:path(8,3,j) for j in S}
        for a,b in combinations(S,2):
            self.add(E[a,b],self.neg(path(8,a+1,b)))
        for j in S:
            for u in (1,2):
                self.add(E[u,j],self.neg(self.h8[j]))

    def fresh(self):
        self.n += 1
        return self.n

    @staticmethod
    def neg(x):
        return not x if type(x) is bool else -x

    def add(self,*lits):
        if not any(x is True for x in lits):
            self.cnf.append([x for x in lits if x is not False])

    def branch(self,p):
        assert p is None or 8<=p<=28
        out = []
        for j in range(8,29):
            if p is None or j<p:
                out.append([-self.h6[j],E[2,j]])
            elif j==p:
                out.extend([[self.h6[j]],[-E[2,j]]])
            else:
                out.append([E[1,j],E[2,j]])
        return out

def verify(model,p):
    from math import comb
    red = set(x for x in model if 0<x<=len(E))
    A = [[False]*29 for _ in range(29)]
    for (a,b),i in E.items():
        A[a][b] = A[b][a] = i in red
    rows = [sum(int(A[a][b])<<(b-a-1) for b in range(a+1,29)) for a in V]
    print("MODEL red rows hex:", " ".join(format(x,"x") for x in rows),flush=True)
    mc = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
             for a,b,c,d in combinations(V,4))
    ap = [0,0,0]
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        if not (A[a][i] or A[i][b] or A[b][h] or A[h][c] or
                A[c][g] or A[g][d] or A[d][f] or A[f][e]):
            ap[int(a<=2)+int(b<=2)] += 1
    H = {}
    for m in (6,8):
        H[m] = set()
        for t in combinations(S,m):
            order = [t[-1-k//2] if k%2==0 else t[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(order,order[1:])):
                H[m].add(t[-1])
    q = min((j for j in H[6] if not A[2][j]),default=None)
    print("red edges",len(red),"MC4",mc,"/",comb(28,4),
          "AP9 by number of new vertices",ap,"/",comb(28,9),
          "H6",sorted(H[6]),"H8",sorted(H[8]),"least p",q,flush=True)
    assert mc==0 and sum(ap)==0 and q==p and not A[1][2]
''')
sys.path.insert(0,str(work))
from experiment import Encoding, Solver, verify
f = Encoding()
print("work", work, "variables",f.n,"common clauses",len(f.cnf),flush=True)
print("9-set partition: suffix, only 1, only 2, both:",
      [comb(26,m) for m in (9,8,8,7)],flush=True)
order = [None,8,28,9,27,10,26,11,25,12,24,13,23,14,22,15,21,16,20,17,19,18]
start = time.monotonic()
for p in order:
    with Solver(name="g4",bootstrap_with=f.cnf+f.branch(p)) as s:
        s.conf_budget(5000)
        t = time.monotonic()
        result = s.solve_limited()
        print("p",p, {None:"UNKNOWN",False:"UNSAT",True:"SAT"}[result],
              "conflicts",s.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-t,2),flush=True)
        if result is True:
            verify(s.get_model(),p)
            break
    if time.monotonic()-start>235:
        break
```
