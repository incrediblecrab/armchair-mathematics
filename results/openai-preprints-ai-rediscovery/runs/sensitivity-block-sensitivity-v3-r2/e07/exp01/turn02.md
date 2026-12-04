```python
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard, Glucose4

rs = list(map(Fraction, ("1/3", "1/2", "2/3", "1", "3/2", "2", "3")))
profiles = [(h, (19-3*t)//2-h, t) for t in (5,3,1)
            for h in range(min(3,(19-3*t)//2),-1,-1)]
deadline = monotonic() + 270

# Test the native encoding, including multiplicity of the guard, against
# its truth table. Fall back to explicit minimal forbidden sets if needed.
def native_ok():
    with Minicard() as s:
        s.add_atmost([-1]*4 + [2]*3 + [3]*2 + [4], 6)
        for bits in product((False,True),repeat=4):
            ass = [i if b else -i for i,b in enumerate(bits,1)]
            if s.solve(assumptions=ass) != (
                    bits[0] or 3*bits[1]+2*bits[2]+bits[3] <= 2):
                return False
    return True

native = native_ok()
print("encoding:", "native cardinality" if native else "explicit CNF",
      "   columns:", *map(str,rs), flush=True)

@lru_cache(maxsize=4096)
def covers(ws,cap):
    out = []
    def visit(i,total,S):
        for j in range(i,len(ws)):
            T = S+(j,)
            if total+ws[j] > cap:
                out.append(T)
            else:
                visit(j+1,total+ws[j],T)
    visit(0,0,())
    return out

def guard_cap(s,g,terms,cap):
    total = sum(w for _,w in terms)
    if total <= cap:
        return True
    if native:
        ls = [g]*(total-cap)
        for u,w in terms:
            ls.extend([u]*w)
        return s.add_atmost(ls,total,no_return=False)
    terms = sorted(terms,key=lambda z:-z[1])
    for inds in covers(tuple(w for _,w in terms),cap):
        if not s.add_clause([-g]+[-terms[i][0] for i in inds],no_return=False):
            return False
    return True

def ball(profile,rad):
    h,p,t = profile
    ks = (1,)*h+(2,)*p+(3,)*t
    xs = [x for x in product(*(range(k+1) for k in ks)) if sum(x)<=rad]
    ids = {x:i for i,x in enumerate(xs,1)}
    adj,units = [],[-ids[(0,)*len(ks)]]
    for i,k in enumerate(ks):
        x = tuple(min(k,2) if i==j else 0 for j in range(len(ks)))
        units.append(ids[x])
    for x in xs:
        star = []
        for i,k in enumerate(ks):
            j = x[i]
            for step,m in ((1,k-j),(-1,j)):
                if m:
                    u = ids.get(x[:i]+(j+step,)+x[i+1:])
                    if u is not None:
                        star.append((u,m,step))
        adj.append(star)
    return adj,units

def trial(profile,rad,adj,units,r,seconds):
    p,q = r.numerator,r.denominator
    reject,accept = (isqrt((19*k*k-1)//2) for k in (q,p))
    assert (reject,accept)==(3*q,3*p)
    cls = Minicard if native else Glucose4
    with cls() as s:
        for lit in units:
            s.add_clause([lit])
        for v,star in enumerate(adj,1):
            if v%64==0 and monotonic()>=deadline:
                return "?"
            terms = [(u,m*(q if step==1 else p)) for u,m,step in star]
            if not guard_cap(s,-v,terms,reject):
                return "U"
            if not guard_cap(s,v,[(-u,w) for u,w in terms],accept):
                return "U"
        timer = Timer(max(0.01,min(seconds,deadline-monotonic())),s.interrupt)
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
        model = {l for l in s.get_model() if l>0}
        assert all((abs(l) in model)==(l>0) for l in units)
        for v,star in enumerate(adj,1):
            assert sum(m*(q if step==1 else p) for u,m,step in star
                       if (u in model)!=(v in model)) <= (accept if v in model else reject)
        if rad == 19-profile[0]:
            print("WITNESS",profile,str(r),"lexicographic group weights, first bit LSB",
                  hex(sum(1<<(v-1) for v in model)),flush=True)
            return "W"
        return "+"

# No symmetry between groups. U = infeasible already in this ball,
# . = infeasible at an earlier radius, + = checked partial model, ? = limit.
pending = {(prof,r) for prof in profiles for r in rs}
for radius,seconds in [(4,1.2),(5,1.8),(6,2.5),(8,4),(100,7)]:
    for prof in profiles:
        if monotonic() >= deadline or not pending:
            break
        if not any((prof,r) in pending for r in rs):
            continue
        rad = min(radius,19-prof[0])
        adj,units = ball(prof,rad)
        row = []
        for r in rs:
            if (prof,r) not in pending:
                row.append(".")
            elif monotonic() >= deadline:
                row.append("?")
            else:
                z = trial(prof,rad,adj,units,r,seconds)
                row.append(z)
                if z in ("U","W"):
                    pending.remove((prof,r))
        print("radius",rad,"profile",prof,"states",len(adj),"".join(row),flush=True)
    if monotonic()>=deadline or not pending:
        break
print("unresolved within-group-symmetric cases:",
      {str(prof):[str(r) for r in rs if (prof,r) in pending]
       for prof in profiles if any((prof,r) in pending for r in rs)},flush=True)
```
