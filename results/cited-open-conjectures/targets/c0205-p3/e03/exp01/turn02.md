```python
from itertools import combinations
from time import monotonic
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("tree14", "/tmp/tree14_rzxu9h9m.py")
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)

src = r'''
from itertools import combinations
from time import monotonic
from pysat.solvers import Cadical153
from pysat.card import CardEnc
from pysat.formula import IDPool

class OrbitSearch:
    def __init__(self, base, tree, diag, disjoint=False):
        self.base = base
        self.support = list(tree) + ([] if diag is None else [(diag,diag)])
        p = IDPool()
        fresh = p.id
        one = self.one = fresh()
        cnf = [[one]]
        def add(*xs):
            z = set(xs)
            if one in z or any(-v in z for v in z):
                return
            z.discard(-one)
            cnf.append(sorted(z))
        def bound(xs, k, lower=False, gate=None):
            if (lower and k <= 0) or (not lower and k >= len(xs)): return
            if (lower and k > len(xs)) or (not lower and k < 0):
                add(*([] if gate is None else [-gate]))
                return
            fn = CardEnc.atleast if lower else CardEnc.atmost
            enc = fn(lits=xs,bound=k,vpool=p).clauses
            cnf.extend(enc if gate is None else [[-gate]+c for c in enc])
        V, H, t = base.V, base.H, base.t
        fixed = {e for i,j in self.support for e in ((i,j),(j,i))}
        arc = self.arc = [[-one]*14 for _ in V]
        for i in H:
            for j in H:
                if i!=j:
                    arc[i][j] = arc[t(j)][t(i)] = fresh()
                arc[i][t(j)] = one if (i,j) in fixed else -one
                if i<=j:
                    arc[t(i)][j] = arc[t(j)][i] = fresh()
        for i in H:
            h = sum((i,j) in fixed for j in H)
            bound([arc[i][j] for j in H if i!=j],4-h,True)
            row = [v for v in arc[t(i)] if v!=-one]
            bound(row,3); bound(row,3,True)

        self.enable = {e:fresh() for e in self.support}
        R = {e:[fresh() for _ in V] for e in sorted(fixed)}
        L = {(i,j):([R[j,i][t(v)] for v in V] if i!=j else
                    [fresh() for _ in V]) for i,j in sorted(fixed)}
        for e,g in self.enable.items():
            i,j = e
            x,y = i,t(j)
            l,r = L[e],R[e]
            add(l[x]); add(r[y])
            s = [fresh() for _ in V]
            for v in V:
                add(-l[v],-r[v]); add(l[v],r[v],s[v])
            bound(s,2,gate=g)
            if i==j:
                bound(r,6,True,g)
            add(-g,*[l[v] for v in V if v!=x])
            add(-g,*[r[v] for v in V if v!=y])
            for a in V:
                for b in V:
                    if (a,b)!=(x,y) and arc[a][b]!=-one:
                        add(-l[a],-r[b],-arc[a][b])
        if disjoint:
            for i in H:
                for j,k in combinations([u for u in H if (i,u) in fixed],2):
                    for v in V:
                        add(-R[i,j][v],-R[i,k][v])
                        add(-L[j,i][v],-L[k,i][v])
        self.threshold = {q:fresh() for q in range(len(self.support)+1)}
        for q,g in self.threshold.items():
            bound(list(self.enable.values()),q,True,g)
        # Necessary intact cuts, independent of all blocker variables.
        cuts = set()
        for size in (2,7):
            sides = combinations(V,2) if size==2 else [tuple(H),tuple(range(7,14))]
            for u in sides:
                U = sum(1<<i for i in u)
                for S in base.deletions:
                    if S.bit_count()!=2 or (size==2 and U&S): continue
                    a = U & ~S
                    b = base.F & ~(U|S)
                    for left,right in ((a,b),(b,a)):
                        c = frozenset(arc[i][j] for i in base.bits(left)
                                      for j in base.bits(right))
                        if one not in c:
                            cuts.add(c-{-one})
        for c in sorted(cuts,key=lambda z:(len(z),tuple(sorted(z)))):
            add(*c)
        self.sol = Cadical153(bootstrap_with=cnf)

    def tryq(self,q,seconds,extra=()):
        deadline = monotonic()+seconds
        s,base = self.sol,self.base
        assumptions = [self.threshold[q]]+[self.enable[e] for e in extra]
        while monotonic()<deadline:
            s.conf_budget(1800)
            ok = s.solve_limited(assumptions=assumptions)
            if ok is None: continue
            if not ok: return "UNSAT",None
            model = set(s.get_model())
            rows = [sum(1<<j for j in base.V if v in model) for a in self.arc
                    for j0 in [0] for v0 in [0]
                    for _unused in [None]
                    for _row in [a]
                    for dummy in []] if False else [
                        sum(1<<j for j,v in enumerate(a) if v in model) for a in self.arc]
            bad = base.failed_cuts(rows)
            if not bad:
                good = base.assess(rows,self.support)
                assert len(good)>=q and set(extra)<=set(good)
                return "SAT",(rows,good)
            for x,y in bad:
                c = {self.arc[i][j] for i in base.bits(x) for j in base.bits(y)}
                assert self.one not in c
                s.add_clause(sorted(c-{-self.one}))
        return "UNKNOWN",None
'''
src = src[:src.index("            rows = [sum")] + '''            rows = [sum(1<<j for j,v in enumerate(a) if v in model) for a in self.arc]
''' + src[src.index("            bad = base.failed_cuts(rows)"):]
with tempfile.NamedTemporaryFile(mode="w",prefix="orbit14_",suffix=".py",delete=False) as f:
    f.write(src)
    print("optional-orbit engine:",f.name,flush=True)
exec(src)

start = monotonic()
best = {0:-1,1:-1}
for diagflag in (0,1):
    for idx,tree in enumerate(old.trees):
        if monotonic()-start > 268: break
        degree = [sum(v in e for e in tree) for v in old.H]
        d = max(old.H,key=lambda i:degree[i]) if diagflag else None
        # No fragment-disjointness lemma or count/gap inequalities in these calls.
        o = OrbitSearch(old,tree,d,False)
        results = []
        lower,upper = -1,len(o.support)
        for q,seconds in [(upper,2.0),(3,3.8),(5,2.0),(4,1.8),(2,0.8),(0,0.5)]:
            if q<=lower or q>upper: continue
            status,model = o.tryq(q,seconds)
            results.append((q,status))
            if status=="UNSAT": upper = q-1
            if model:
                rows,good = model
                lower = max(lower,len(good))
                if lower>best[diagflag]:
                    best[diagflag]=lower
                    print("intact record",idx,"diag",d,"rows",rows,"critical orbits",good,flush=True)
        o.sol.delete()
        print("tree",idx,"diag",d,"queries",results,"bounds",(lower,upper),flush=True)
```
