```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="ap6ptr_"))
module = work / "experiment.py"
module.write_text(r'''
from itertools import combinations
from functools import lru_cache
from threading import Timer
from pysat.solvers import Solver

class Formula:
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]
    def var(self):
        self.nv += 1
        return self.nv
    def add(self, *lits):
        s = set(lits)
        if 1 in s or any(-i in s for i in s):
            return
        self.cl.append(sorted(s - {-1}, key=abs))
    def OR(self, *xs):
        s = set(xs)
        if 1 in s or any(-x in s for x in s):
            return 1
        s.discard(-1)
        if not s:
            return -1
        if len(s) == 1:
            return s.pop()
        s = sorted(s, key=abs)
        t = self.var()
        self.cl.append([-t] + s)
        self.cl.extend([t, -x] for x in s)
        return t
    def AND(self, *xs):
        return -self.OR(*(-x for x in xs))
    def first(self, xs):
        seen = -1
        first, before = [], []
        for x in xs:
            before.append(seen)
            first.append(self.AND(x, -seen))
            seen = self.OR(seen, x)
        return first, before, seen
    def thresholds(self, xs, cap):
        # Output h[s] is equivalent to sum(xs) >= s, not just implied by it.
        xs = list(xs)
        if not xs: return [1]
        if len(xs) == 1: return [1, xs[0]]
        mid = len(xs)//2
        a = self.thresholds(xs[:mid], cap)
        b = self.thresholds(xs[mid:], cap)
        h = [1] + [self.var() for _ in range(min(cap, len(xs)))]
        for i in range(len(a)):
            for j in range(len(b)):
                k = i+j
                if 0 < k < len(h):
                    self.add(-a[i], -b[j], h[k])
                if k+1 < len(h):
                    self.add(-h[k+1], a[i+1] if i+1<len(a) else -1,
                             b[j+1] if j+1<len(b) else -1)
        return h
    def exact(self, xs, k):
        xs = list(xs)
        if k==0:
            for t in xs: self.add(-t)
        else:
            h = self.thresholds(xs, k+1)
            self.add(h[k])
            if len(h)>k+1: self.add(-h[k+1])

def build(n, budget, strengthen=True):
    F = Formula()
    V = range(n)
    pairs = list(combinations(V,2))
    E = {p:F.var() for p in pairs}
    rows = [[(i,j) for j in range(i+1,n)] for i in V]
    cols = [[(i,j) for i in range(j)] for j in V]
    def sweep(cells, groups):
        take, before, flags = {}, {}, []
        for g in groups:
            h,b,s = F.first([cells[p] for p in g])
            take.update(zip(g,h)); before.update(zip(g,b)); flags.append(s)
        return take,before,flags
    m,earlierrow,fm = sweep(E,cols)
    d,earliercol,fd = sweep(E,rows)
    nonm = {p:F.AND(E[p],earlierrow[p]) for p in pairs}
    nond = {p:F.AND(E[p],earliercol[p]) for p in pairs}
    revrows,revcols = [r[::-1] for r in rows],[c[::-1] for c in cols]
    u,farthercol,fu = sweep(nonm,revrows)
    v,largerrow,fv = sweep(nond,revcols)
    overlap = []
    for p in pairs:
        F.add(-E[p],-farthercol[p],-largerrow[p])
        F.add(-E[p],m[p],d[p],u[p],v[p])
        # Each pointer already implies E by construction.
        overlap.append(F.AND(F.OR(m[p],u[p]),F.OR(d[p],v[p])))
    outer_flags = fm[1:]+fu[1:n-1]
    inner_flags = fd[:n-1]+fv[2:]
    delta = (4*n-10)-budget
    assert delta in (0,1)
    if not delta:
        for t in outer_flags+inner_flags: F.add(t)
        # Three known shared cells, plus the distinct v[n-1] in the last column.
        for p,t in zip(pairs,overlap):
            if p in [(0,1),(0,2),(n-2,n-1)]: F.add(t)
            elif p[1]!=n-1: F.add(-t)
            else:
                F.add(-t,v[p]); F.add(t,-v[p])
    else:
        for flags in (outer_flags,inner_flags):
            for a,b in combinations(flags,2): F.add(a,b)
    F.exact([-t for t in outer_flags+inner_flags]+overlap, 4+delta)
    if strengthen:
        # Exact deficiency, independently, for each of the two four-pass peelings.
        for leftover, firstgroups, secondgroups, flags, firstidx, secondidx in [
            ({p:F.AND(nonm[p],-u[p]) for p in pairs},cols,revrows,
             outer_flags,range(2,n-1),range(2,n-2)),
            ({p:F.AND(nond[p],-v[p]) for p in pairs},rows,revcols,
             inner_flags,range(n-3),range(4,n))
        ]:
            take,_,fa = sweep(leftover, firstgroups)
            rest = {p:F.AND(leftover[p],-take[p]) for p in pairs}
            last,_,fb = sweep(rest,secondgroups)
            for p in pairs: F.add(-rest[p],last[p])
            F.exact([-t for t in flags+[fa[i] for i in firstidx]+[fb[i] for i in secondidx]], delta)
    for s in combinations(V,5):
        F.add(*(E[p] for p in combinations(s,2)))
    return F,E

def branch(F,E,n,budget,x,a):
    W = [i for i in range(n) if i!=x]
    def edge(i,j): return E[min(i,j),max(i,j)]
    bx = {i:edge(x,i) for i in W}
    # x is the FIRST vertex of blue degree six, so the position cases cover all.
    for i in range(n):
        low = 7 if i<x else 6
        h = F.thresholds((edge(i,j) for j in range(n) if i!=j), 7)
        F.add(h[low])
        if i==x: F.add(-h[7])
    outside, insideB = [], []
    for i,j in combinations(W,2):
        outside.append(F.AND(edge(i,j),F.OR(bx[i],bx[j])))
        insideB.append(F.AND(edge(i,j),bx[i],bx[j]))
    q = budget-6-a
    F.exact(outside,q)
    # e(B) >= sum_{v in B}(deg(v)-1) - q.
    priorBmin = max(0,6-(n-1-x))
    hb = F.thresholds(insideB, 15)
    F.add(hb[30+priorBmin-q])
    F.add(-hb[15])
    # Each vertex in A has >=5 blue neighbours in A, by the supplied
    # 12-vertex upper bound for a red-triangle-free avoiding set.
    for i in W:
        h = F.thresholds((F.AND(edge(i,j),-bx[j]) for j in W if j!=i),5)
        F.add(bx[i],h[5])

def checked_rup(clauses, proof):
    with Solver(name='m22', bootstrap_with=clauses) as ck:
        if not ck.propagate()[0]: return 0
        count=0
        for line in proof:
            if line.startswith('d'): continue
            c=list(map(int,line.split()))
            if not c or c[-1]!=0: raise ValueError(('proof format',line))
            c.pop()
            if ck.propagate(assumptions=[-t for t in c])[0]:
                raise ValueError(('not RUP',count,c))
            count += 1
            if not c: return count
            ck.add_clause(c)
        if not ck.propagate()[0]: return count
        raise ValueError('no certified contradiction')

def direct(n,blue):
    rk=sum(all(p not in blue for p in combinations(s,2)) for s in combinations(range(n),5))
    ap=sum(all(p in blue for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
           for a,b,c,d,e,f in combinations(range(n),6))
    return rk,ap

def solvebranch(n,budget,x,a,seconds=4,conflicts=2500):
    F,E=build(n,budget)
    branch(F,E,n,budget,x,a)
    with Solver(name='g4', bootstrap_with=F.cl, with_proof=True) as sol:
        sol.conf_budget(conflicts)
        timer=Timer(seconds,sol.interrupt); timer.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally: timer.cancel()
        stats=sol.accum_stats()['conflicts']
        if answer is False:
            return 'RUP',checked_rup(F.cl,sol.get_proof()),stats
        if answer is True:
            pos=set(sol.get_model())
            blue={p for p,t in E.items() if t in pos}
            cert=direct(n,blue)
            A={i for i in range(n) if i!=x and tuple(sorted((i,x))) not in blue}
            assert cert==(0,0) and len(blue)==budget and len(A)==18 and sum(p in blue for p in combinations(sorted(A),2))==a
            return 'SAT',hex(sum(1<<k for k,p in enumerate(E) if p in blue)),cert
        return 'UNKNOWN',stats
''')
import sys, time
sys.path.insert(0,str(work))
from experiment import *
print("module:",module,flush=True)

# Exhaustive independent check of both the individual central-cell predicate
# and the family/overlap restrictions on extremal and near-extremal six-vertex graphs.
from collections import Counter
n=6
P=list(combinations(range(n),2))
stats=Counter()
for mask in range(1<<len(P)):
    B={p for k,p in enumerate(P) if mask>>k&1}
    m=[min((i for i in range(j) if (i,j) in B),default=n) for j in range(n)]
    d=[min((j for j in range(i+1,n) if (i,j) in B),default=n) for i in range(n)]
    u=[max((j for j in range(i+1,n) if (i,j) in B and m[j]<i),default=i) for i in range(n)]
    v=[max((i for i in range(j) if (i,j) in B and d[i]<j),default=-1) for j in range(n)]
    central={p for p in B if u[p[0]]>p[1] and v[p[1]]>p[0]}
    explicit={(1,4)} if {(0,5),(1,5),(1,4),(2,4),(2,3)}<=B else set()
    assert central==explicit
    if central:
        stats['AP6']+=1
        continue
    O={(i,j) for i,j in B if i==m[j] or j==u[i]}
    I={(i,j) for i,j in B if j==d[i] or i==v[j]}
    assert O|I==B
    if len(B) in (13,14):
        assert len(O)>=8 and len(I)>=8
        if len(B)==14:
            assert O&I=={(0,1),(0,2),(4,5),(v[5],5)}
        stats[len(B),len(O),len(I),len(O&I)]+=1
print("six-vertex counts:",dict(stats),flush=True)

start=time.monotonic()
for budget in (90,89):
    for x in (24,0,23,12):
        for a in range(58,budget-28):
            if time.monotonic()-start>235: break
            result=solvebranch(25,budget,x,a,seconds=2,conflicts=1400)
            print("budget, 1-based first anchor, e(A), result:",budget,x+1,a,result,flush=True)
            if result[0]=='SAT': raise SystemExit
        if time.monotonic()-start>235: break
```

