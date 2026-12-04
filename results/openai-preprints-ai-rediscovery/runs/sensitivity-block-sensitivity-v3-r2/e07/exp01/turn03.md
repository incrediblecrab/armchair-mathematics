```python
from itertools import combinations
from fractions import Fraction
from math import comb
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard

rs = list(map(Fraction, ("1/3","1/2","2/3","1","3/2","2","3")))
profiles = [(h,(19-3*t)//2-h,t) for t in (5,3,1)
            for h in range(min(3,(19-3*t)//2),-1,-1)]
deadline = monotonic()+265

def ball(prof,R):
    h,p,t = prof
    sizes = [1]*h+[2]*p+[3]*t
    n = sum(sizes)
    groups = []
    pos = 0
    for k in sizes:
        groups.append(tuple(range(pos,pos+k)))
        pos += k
    xs = [sum(1<<i for i in C) for k in range(R+1)
          for C in combinations(range(n),k)]
    ids = {x:i for i,x in enumerate(xs,1)}
    units = [-ids[0]]
    for G in groups:
        for C in combinations(G,min(len(G),2)):
            units.append(ids[sum(1<<i for i in C)])
    # WLOG canonicalize the weight-one layer ONLY: first permute bits
    # within each group, then permute equal-sized groups by decreasing
    # number of accepting singletons. No equality of labels is imposed.
    order = []
    for G in groups:
        for i,j in zip(G,G[1:]):
            order.append([ids[1<<i],-ids[1<<j]])
    for G,H in zip(groups,groups[1:]):
        if len(G)==len(H):
            for i,j in zip(G,H):
                order.append([ids[1<<i],-ids[1<<j]])
    stars = []
    for x in xs:
        down = [ids[x^(1<<i)] for i in range(n) if x>>i&1]
        up = [] if x.bit_count()==R else [
            ids[x^(1<<i)] for i in range(n) if not x>>i&1]
        stars.append((up,down))
    return xs,units,order,stars

def trial(data,r,sec):
    xs,units,order,stars = data
    p,q = r.numerator,r.denominator
    with Minicard() as s:
        for l in units:
            s.add_clause([l])
        for cl in order:
            s.add_clause(cl)
        for v,(up,down) in enumerate(stars,1):
            if v%512==0 and monotonic()>deadline:
                return "?"
            terms = up*q+down*p
            total = len(terms)
            # If center is false, accepting neighbors cost <=3q.
            if total>3*q and not s.add_atmost(
                    terms+[-v]*(total-3*q),total,no_return=False):
                return "U"
            if total>3*p and not s.add_atmost(
                    [-u for u in terms]+[v]*(total-3*p),total,no_return=False):
                return "U"
        timer = Timer(max(.01,min(sec,deadline-monotonic())),s.interrupt)
        timer.start()
        try:
            ok = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is None:
            return "?"
        if not ok:
            return "U"
        true = {l for l in s.get_model() if l>0}
        assert all((abs(l) in true)==(l>0) for l in units)
        for v,(up,down) in enumerate(stars,1):
            cost = q*sum((u in true)!=(v in true) for u in up)
            cost += p*sum((u in true)!=(v in true) for u in down)
            assert cost<=3*(p if v in true else q)
        return "+"

pending = {(prof,r) for prof in profiles for r in rs}
print("Unrestricted labels; columns:",*map(str,rs),flush=True)
for R,sec in [(3,.8),(4,1.8),(5,3)]:
    for prof in profiles:
        if monotonic()>=deadline:
            break
        if not any((prof,r) in pending for r in rs):
            continue
        data = ball(prof,R)
        row = []
        for r in rs:
            if (prof,r) not in pending:
                row.append(".")
            elif monotonic()>=deadline:
                row.append("?")
            else:
                z=trial(data,r,sec)
                row.append(z)
                if z=="U":
                    pending.remove((prof,r))
        print("radius",R,"profile",prof,"vertices",len(data[0]),"".join(row),flush=True)
    if monotonic()>=deadline or not pending:
        break
print("pending",len(pending),flush=True)
```
