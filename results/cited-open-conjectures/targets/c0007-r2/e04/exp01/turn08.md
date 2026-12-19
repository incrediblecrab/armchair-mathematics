```python
from itertools import combinations as C
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Order-coordinate test shared by all 18 root templates. Use the tight
# blue edge budget twice: as at most two empty lines in the four deletion
# passes, and as at most five units of excess above minimum blue degree 7.
n = 25
V = range(n)
E = list(C(V, 2))
edge = {p: i+1 for i,p in enumerate(E)}
p = IDPool(start_from=301)
F = []

def AND(a,b):
    if a is False or b is False: return False
    if a is True: return b
    if b is True: return a
    z = p.id()
    F.extend([[-z,a],[-z,b],[-a,-b,z]])
    return z

def OR(a,b):
    if a is False: return b
    if b is False: return a
    z = p.id()
    F.extend([[z,-a],[z,-b],[a,b,-z]])
    return z

def line_pass(prev, lines, exact_prev=None):
    nxt, exact, ends = {}, {}, []
    for line in lines:
        seen = seen2 = False
        for e in line:
            x = prev.get(e,False)
            y = AND(x,seen)
            if y is not False:
                nxt[e]=y
            if exact_prev is not None:
                z=AND(edge[e],seen2)
                if z is not False:
                    exact[e]=z
                seen2=OR(seen2,exact_prev.get(e,False))
            seen=OR(seen,x)
        if seen is not False:
            ends.append(seen)
    return nxt,exact,ends

cols = [[(i,j) for i in range(j)] for j in V]
rows = [[(i,j) for j in range(n-1,i,-1)] for i in V]
h1,_,e1=line_pass(edge,cols)
h2,walk2,e2=line_pass(h1,rows,h1)
h3,walk3,e3=line_pass(h2,cols,walk2)
h4,walk4,e4=line_pass(h3,rows,walk3)
# walk4 at (c,d) means five blue edges af,bf,be,ce,cd with
# a<b<c<d<e<f. Unlike the deletion survivors, this is an equivalence.
F.extend([[-x] for x in set(h4.values())|set(walk4.values())])
ends=e1+e2+e3+e4
assert list(map(len,(e1,e2,e3,e4)))==[24,23,22,21]

def atmost(lits,k):
    if k==0: return [[-x] for x in lits]
    return CardEnc.atmost(lits,k,vpool=p,encoding=EncType.seqcounter).clauses

def thresholds(lits,limit):
    # Unary threshold circuit, with both directions enforced so excess
    # degree bits can also be inspected in models.
    t=[True]+[False]*limit
    for x in lits:
        for i in range(limit,0,-1):
            t[i]=OR(t[i],AND(t[i-1],x))
    return t

excess=[]
for i in V:
    degree=thresholds([edge[min(i,j),max(i,j)] for j in V if j!=i],13)
    F.extend([[degree[7]],[-degree[13]]])
    excess.extend(degree[8:13])
def k5clauses():
    return [[edge[a,b] for a,b in C(T,2)] for T in C(V,5)]

def timed(s,secs):
    clock=Timer(secs,s.interrupt)
    clock.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        clock.cancel(); clock.join(); s.clear_interrupt()

def inspect(s):
    pos={x for x in s.get_model() if x>0}
    blue={e for e in E if edge[e] in pos}
    redmask=sum(1<<i for i,e in enumerate(E) if e not in blue)
    ds=[sum(v in e for e in blue) for v in V]
    k5=sum(all(e not in blue for e in C(T,2)) for T in C(V,5))
    ap=sum(all(e in blue for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
           for a,b,c,d,e,f in C(V,6))
    assert ap==0 and min(ds)>=7
    return (len(blue),tuple(sorted(Counter(ds).items())),k5,ap,hex(redmask))

# Omitting red K5 avoidance initially tests whether near-saturation of the
# ordered path bound already kills a whole edge count. Any UNSAT here
# excludes that count for every template; SAT here alone is not a witness.
for b in (88,89,90):
    missing=90-b
    units=2*b-175
    cnf=F+atmost([-x for x in ends],missing)+atmost(excess,units)
    print("blue",b,"empty-line cap",missing,"degree excess cap",units,
          "vars",p.top,"clauses",len(cnf),flush=True)
    with Solver(name='g4',bootstrap_with=cnf) as s:
        tick=monotonic()
        r=timed(s,30)
        print("order/degree relaxation",r,"seconds",round(monotonic()-tick,2),
              "model" if r else "conflicts",inspect(s) if r else s.accum_stats()['conflicts'],
              flush=True)
        if r is False: continue
        if r is True and inspect(s)[2]==0:
            print("verified avoider",inspect(s),flush=True)
            break
        s.append_formula(k5clauses())
        tick=monotonic()
        r=timed(s,53)
        print("with all red K5 clauses",r,"seconds",round(monotonic()-tick,2),
              "model" if r else "cumulative conflicts",
              inspect(s) if r else s.accum_stats()['conflicts'],flush=True)
        if r is True:
            assert inspect(s)[2:4]==(0,0)
            break
```
