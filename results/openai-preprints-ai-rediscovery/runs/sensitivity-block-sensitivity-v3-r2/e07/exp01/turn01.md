```python
from fractions import Fraction as F
from functools import cmp_to_key, lru_cache
from itertools import product
from math import isqrt, floor, sqrt
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

# Represent x + y*sqrt(19/2) exactly.
D = F(19, 2)
def sign(x):
    return int(x > 0) - int(x < 0)

def sgn(x, y):
    if not x or not y or sign(x) == sign(y):
        return sign(x or y)
    return sign(x) * sign(x*x - D*y*y)

def cmp(z, w):
    return sgn(z[0]-w[0], z[1]-w[1])

# A negative edge (accepting lower vertex, rejecting upper vertex)
# requires both 1 < r*R and r < R. Without a negative edge the function
# is monotone. A maximal reject then has at least h+p+2t missing bits:
# its complement hits every forced singleton, pair, and triangle edge.
# All missing bits cross upwards, contradicting h+p+2t > 3.
lo, hi = (F(0), 1/D), (F(0), F(1))
cuts = {lo, hi}
ab = [(a,b) for a in range(20) for b in range(20-a)]
for a,b in ab:
    if b and a <= 3:
        cuts.add((F(-a,b), F(1,b)))
    if a and b <= 3:
        cuts.add((F(a*b)/(D-b*b), F(a)/(D-b*b)))
cuts = sorted((z for z in cuts if cmp(lo,z) <= 0 and cmp(z,hi) <= 0),
              key=cmp_to_key(cmp))

def rational_between(z,w):
    for q in range(1,100000):
        p = floor(q*(float(z[0])+float(z[1])*sqrt(9.5)))+1
        for num in (p,p+1):
            t = (F(num,q), F(0))
            if cmp(z,t) < 0 and cmp(t,w) < 0:
                return t[0]
    raise ArithmeticError("no interior sample")

def budgets(r):
    p,q = r.numerator,r.denominator
    return tuple(isqrt((19*k*k-1)//2) for k in (q,p))

def menu(r):
    p,q = r.numerator,r.denominator
    return sum(1 << (j*len(ab)+i)
               for j,K in enumerate(budgets(r))
               for i,(a,b) in enumerate(ab) if q*a+p*b <= K)

# At a cut, strict inequalities allow no pattern absent on either side.
# Discard interval menus contained in another menu (both labels together).
menus = {}
for z,w in zip(cuts,cuts[1:]):
    r = rational_between(z,w)
    menus.setdefault(menu(r),r)
rs = sorted(r for m,r in menus.items()
            if not any(m != n and (m | n) == n for n in menus))
assert all(any(m | menu(r) == menu(r) for r in rs) for m in menus)
print("interior intervals:",len(cuts)-1,"maximal menus:",list(map(str,rs)),flush=True)

@lru_cache(maxsize=16384)
def covers(weights,cap):
    # The weights are descending. A subset that first exceeds cap on
    # adding its smallest weight is an inclusion-minimal forbidden set.
    ans = []
    def visit(i,total,S):
        for j in range(i,len(weights)):
            T = S+(j,)
            v = total+weights[j]
            if v > cap:
                ans.append(T)
            else:
                visit(j+1,v,T)
    visit(0,0,())
    return ans

@lru_cache(None)
def ball(sizes,radius):
    states = [x for x in product(*(range(k+1) for k in sizes))
              if sum(x) <= radius]
    idx = {x:i+1 for i,x in enumerate(states)}
    stars,units = [],[]
    for x in states:
        v = idx[x]
        nonzero = [i for i,j in enumerate(x) if j]
        if not nonzero:
            units.append(-v)
        elif len(nonzero) == 1:
            i = nonzero[0]
            if x[i] == (1 if sizes[i] == 1 else 2):
                units.append(v)
        adj = []
        for i,(j,k) in enumerate(zip(x,sizes)):
            for step,mult in ((1,k-j),(-1,j)):
                if mult:
                    y = x[:i]+(j+step,)+x[i+1:]
                    if y in idx:
                        adj.append((idx[y], mult, step))
        stars.append(adj)
    return states,stars,units

deadline = monotonic()+255
def solve_ball(sizes,radius,r,seconds):
    states,stars,units = ball(sizes,radius)
    p,q = r.numerator,r.denominator
    caps = budgets(r)
    with Glucose4() as sat:
        for lit in units:
            sat.add_clause([lit])
        for v,adj in enumerate(stars,1):
            if v % 128 == 0 and monotonic() >= deadline:
                return "timeout",None
            order = sorted(((m*(q if step == 1 else p),u)
                            for u,m,step in adj),reverse=True)
            weights = tuple(w for w,_ in order)
            vs = [u for _,u in order]
            for label,cap in enumerate(caps):
                guard,sg = (-v,1) if label else (v,-1)
                for S in covers(weights,cap):
                    if not sat.add_clause([guard]+[sg*vs[i] for i in S],
                                          no_return=False):
                        return "UNSAT",None
        timer = Timer(max(0.01,min(seconds,deadline-monotonic())),sat.interrupt)
        timer.start()
        try:
            ok = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is None:
            return "timeout",None
        if not ok:
            return "UNSAT",None
        model = {lit for lit in sat.get_model() if lit > 0}
        assert all((abs(l) in model) == (l > 0) for l in units)
        for v,adj in enumerate(stars,1):
            cost = sum(m*(q if step == 1 else p) for u,m,step in adj
                       if (u in model) != (v in model))
            assert cost <= caps[int(v in model)]
        if radius == sum(sizes):
            return "WITNESS",hex(sum(1 << (v-1) for v in model))
        return "partial-SAT",None

# Five triangles, two singletons: smallest quotient by vertex count.
# Variables are independent across different groups, even of the same size.
sizes = (1,1,3,3,3,3,3)
pending = list(rs)
for radius,seconds in [(4,2),(6,3),(9,5),(sum(sizes),8)]:
    result = {}
    for r in pending.copy():
        if monotonic() >= deadline:
            break
        status,witness = solve_ball(sizes,radius,r,seconds)
        result[str(r)] = status
        if status == "UNSAT":
            pending.remove(r)
        if witness is not None:
            print("full labeling: lexicographic group weights, first bit LSB",
                  str(r),witness,flush=True)
            break
    print("profile (2,0,5), radius",radius,result,flush=True)
    if not pending or "WITNESS" in result.values() or monotonic() >= deadline:
        break
```
