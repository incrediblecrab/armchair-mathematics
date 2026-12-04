```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard

# Find common subinstances: every profile contains at least seven disjoint
# blocks of size <=2. Pad each singleton with an ignored bit and retain
# one edge from each triangle. Can seven forced pairs alone suffice?
# Also test intervals of consecutive menus using the weakest rejecting
# budget (left endpoint) and weakest accepting budget (right endpoint).
rs = list(map(F,("1/3","1/2","2/3","1","3/2","2","3")))
end = monotonic()+265

@lru_cache(maxsize=3)
def ball(m,R):
    n=2*m
    xs=[sum(1<<i for i in c) for d in range(R+1) for c in combinations(range(n),d)]
    ids={x:v for v,x in enumerate(xs,1)}
    adj=[]
    for x in xs:
        down=[ids[x^(1<<i)] for i in range(n) if x>>i&1]
        up=[] if x.bit_count()==R else [ids[x^(1<<i)] for i in range(n) if not x>>i&1]
        adj.append((up,down))
    # Lex-maximize the common label vector on the first two layers under
    # each individual endpoint swap and each two-row interchange.
    prefix=[x for x in xs if x.bit_count()<=2]
    perms=[[(2*i,2*i+1)] for i in range(m)]
    perms += [[(2*i,2*j),(2*i+1,2*j+1)] for i,j in combinations(range(m),2)]
    lex=[]
    top=len(xs)
    for perm in perms:
        g=[]
        for x in prefix:
            y=x
            for i,j in perm:
                if ((y>>i)^(y>>j))&1: y^=1<<i|1<<j
            a,b=ids[x],ids[y]
            if a>=b: continue
            lex += [g+[a,-b], g+[a,b,top+1], g+[-a,-b,top+1]]
            top+=1
            g=[-top]
    return adj,lex,[-ids[0]]+[ids[3<<(2*i)] for i in range(m)]

def solve(m,R,i,j,budget):
    up0,up1=rs[i],rs[j]
    adj,lex,units=ball(m,R)
    with Minicard() as s:
        for l in units: s.add_clause([l])
        s.append_formula(lex)
        for v,(up,dn) in enumerate(adj,1):
            if v%256==0 and monotonic()>end: return "?"
            for r,lab in ((up0,0),(up1,1)):
                p,q=r.numerator,r.denominator
                ls=up*q+dn*p
                cap=3*(p if lab else q)
                if len(ls)<=cap: continue
                sign=1 if lab==0 else -1
                if not s.add_atmost([sign*l for l in ls]+[-sign*v]*(len(ls)-cap),
                                    len(ls),no_return=False):
                    return "U"
        t=Timer(max(.02,min(budget,end-monotonic())),s.interrupt); t.start()
        try: ok=s.solve_limited(expect_interrupt=True)
        finally: t.cancel();t.join()
        if ok is None: return "?"
        if not ok: return "U"
        M={l for l in s.get_model() if l>0}
        assert all((abs(l) in M)==(l>0) for l in units)
        for v,(up,dn) in enumerate(adj,1):
            r=up1 if v in M else up0
            assert (sum((u in M)!=(v in M) for u in up)+
                    r*sum((u in M)!=(v in M) for u in dn))<=3*(r if v in M else 1)
        return "+"

print("Forced disjoint pairs only; unrestricted labels.",flush=True)
# Learn a Pareto frontier in (m, low ratio, high ratio). U for m rows
# implies U for every larger m by fixing extra rows to zero.
solved=set()
def test(m,R,i,j,b):
    if any(n<=m and a<=i and j<=z for n,a,z in solved): return "."
    st=solve(m,R,i,j,b)
    if st=="U": solved.add((m,i,j))
    return st
for R,b in [(4,2.0),(5,3.0)]:
    for m in (7,8,9):
        if monotonic()>end: break
        row=[test(m,R,i,i,b) if monotonic()<end else "?" for i in range(7)]
        print("radius",R,"pairs",m,"".join(row),flush=True)
for m in (6,7,8,9):
    for w in (6,3,2,1,0):
        if monotonic()>end: break
        row=[test(m,4,i,i+w,1.8) if monotonic()<end else "?" for i in range(7-w)]
        print("radius 4 pairs",m,"index span",w,"".join(row),flush=True)
front=[(m,str(rs[i]),str(rs[j])) for m,i,j in sorted(solved)
       if not any((n,a,b)!=(m,i,j) and n<=m and a<=i and j<=b for n,a,b in solved)]
print("sufficient pair-only UNSAT subinstances (rows,r_min,r_max):",front,flush=True)
```
