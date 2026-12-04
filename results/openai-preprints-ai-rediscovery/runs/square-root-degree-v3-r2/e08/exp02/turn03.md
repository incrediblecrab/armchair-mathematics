```python
from itertools import product, permutations
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

def frontier(b,budget):
    deadline=monotonic()+budget
    sl=Solver(name="g4")
    top=1
    sl.add_clause([1])
    def new():
        nonlocal top
        top+=1
        return top
    pts=sorted((s for s in product((-1,0,1), repeat=b)
                if next((x for x in s if x),0)==1),
               key=lambda s:(sum(x!=0 for x in s),s))
    ix={s:i for i,s in enumerate(pts)}
    w=[2**s.count(0) for s in pts]
    vars=[tuple(new() for _ in range(3)) for s in pts] # -,0,+
    for v in vars:
        sl.add_clause(v)
        for i,j in [(0,1),(0,2),(1,2)]: sl.add_clause([-v[i],-v[j]])

    # Lex leader on the table under input permutations, respecting antipodal signs.
    for perm in permutations(range(b)):
        if perm==tuple(range(b)): continue
        if b==5 and sum(i!=v for i,v in enumerate(perm))!=2: continue
        prefix=1
        for i,s in enumerate(pts):
            t=tuple(s[a] for a in perm)
            a=next(x for x in t if x)
            j=ix[tuple(a*x for x in t)]
            u,v=vars[i],vars[j][::a]
            if u==v: continue
            p=new()
            for l in range(3):
                sl.add_clause([-prefix,-u[l],-v[l],p])
                for k in range(l): sl.add_clause([-prefix,-u[l],-v[k]])
            prefix=p

    # Compile an exact integer linear constraint into a ternary branching program.
    def diagram(coeff,square=False,ge=False):
        items=sorted(((i,c) for i,c in enumerate(coeff) if c),
                     key=lambda a:-abs(a[1]))
        N=len(items)
        terms=[(c,0,c) if square else (-c,0,c) for _,c in items]
        lo=[0]*(N+1); hi=lo.copy(); g=lo.copy()
        for k in reversed(range(N)):
            lo[k]=lo[k+1]+min(terms[k]); hi[k]=hi[k+1]+max(terms[k])
            g[k]=gcd(g[k+1],abs(items[k][1]))
        @lru_cache(None)
        def rec(k,t):
            if t>hi[k]: return -1
            if ge and t<=lo[k]: return 1
            if t<lo[k] or (not ge and g[k] and t%g[k]): return -1
            if k==N: return 1
            vs=[rec(k+1,t-d) for d in terms[k]]
            if vs[0]==vs[1]==vs[2]: return vs[0]
            p=new()
            for u,v in zip(vars[items[k][0]],vs):
                if v!=1: sl.add_clause([-p,-u,v])
            return p
        return rec

    required=diagram(w,True)(0,4**(b-1))
    sl.add_clause([required])
    unit=4**(b-1)
    obj=[v*sum(s) for s,v in zip(pts,w)]
    objroot=diagram(obj,ge=True)
    M=((0,1,0),(-1,0,1),(1,-2,1))
    rows=[]
    from math import prod
    for ex in product(range(3),repeat=b):
        i,j=ex.count(1),ex.count(2)
        if not i+j: continue
        c=[prod(M[e][x+1] for e,x in zip(ex,s)) for s in pts]
        rows.append((i,j,c))
    roots={}
    solved={}
    witnesses=[(unit,[v[0] for v in pts])]
    cap={4:F(55,32),5:F(125,64)}[b]
    # An upper bound from any looser previously solved model is reusable.
    for r in [F(1),F(3,2),F(2)]:
        cost=[(i+r*j)/(1 if i%2 else r) for i,j,c in rows]
        print("b,r",b,r,flush=True)
        for D in sorted(set(cost)):
            if D<1: continue
            bad=frozenset(k for k,v in enumerate(cost) if v>D)
            def valid(table):
                return all(sum(v*(x if rows[k][0]%2 else x*x)
                               for v,x in zip(rows[k][2],table))==0 for k in bad)
            lb=max(v for v,t in witnesses if valid(t))
            ub=min([int(cap*unit)]+[v for k,v in solved.items() if k<=bad])
            for k in bad:
                if k not in roots:
                    i,j,c=rows[k]
                    roots[k]=diagram(c,square=not i%2)(0,0)
            ass=[roots[k] for k in bad if roots[k]!=1]
            started=monotonic()
            while lb<ub:
                t=(ub+lb+1)//2
                root=objroot(0,t)
                limit=min(deadline-monotonic(),(5 if b==4 else 3)-(monotonic()-started))
                if limit<=0: break
                timer=Timer(limit,sl.interrupt); timer.start()
                try: res=sl.solve_limited(assumptions=ass+[root],expect_interrupt=True)
                finally: timer.cancel(); timer.join(); sl.clear_interrupt()
                if res is None: break
                if not res:
                    ub=t-1; continue
                m=set(sl.get_model())
                table=[next(k-1 for k,l in enumerate(v) if l in m) for v in vars]
                assert sum(q*x*x for q,x in zip(w,table))==unit and valid(table)
                val=sum(q*x for q,x in zip(obj,table))
                assert val>=t
                lb=val; witnesses.append((val,table))
            solved[bad]=min(solved.get(bad,ub),ub)
            print(str(D),str(F(lb,unit)),str(F(ub,unit)),flush=True)
            if monotonic()>deadline: break
        if monotonic()>deadline: break
    sl.delete()

frontier(4,105)
frontier(5,150)
```
