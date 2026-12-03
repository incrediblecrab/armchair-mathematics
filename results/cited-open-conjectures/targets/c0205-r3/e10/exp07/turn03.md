```python
from itertools import combinations
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
from pysat.solvers import Solver

R = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
V = (1 << 14) - 1

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

def mask(it):
    return sum(1 << i for i in it)

pool = IDPool()
cnf = []
def card(v,k,fn):
    cnf.extend(fn(lits=v,bound=k,vpool=pool).clauses)

a = [[pool.id() for z in range(3)] for i in R]  # old -> new
b = [[pool.id() for z in range(3)] for i in R]  # new -> old
for i,r in enumerate(R):
    card(a[i]+b[i],2,CardEnc.equals)
    cnf.append(a[i] if r.bit_count()==3 else b[i])
for z in range(3):
    ai = [v[z] for v in a]
    bi = [v[z] for v in b]
    for v,k in ((ai,4),(bi,4),(ai+bi,9)):
        card(v,k,CardEnc.atleast)
columns = [[t[i][z] for i in range(14) for t in (a,b)] for z in range(3)]
for left,right in zip(columns,columns[1:]):
    p = pool.id()
    cnf.append([p])
    for l,r in zip(left,right):
        q = pool.id()
        cnf.extend([[-p,l,-r],[-p,l,r,q],[-p,-l,-r,q]])
        p = q

cache = {}
def hit(side,m,z):
    key = side,m,z
    if key not in cache:
        h = cache[key] = pool.id()
        vs = [(a if side==0 else b)[i][z] for i in bits(m)]
        cnf.extend([[-v,h] for v in vs])
        cnf.append([-h]+vs)
    return cache[key]

choices = {(i,j):[] for i,r in enumerate(R) for j in bits(r)}
old_zero = 0
for U in range(1,V):
    boundary = twice = 0
    for i in bits(U):
        twice |= boundary & R[i]
        boundary |= R[i]
    boundary &= ~U
    free = V & ~(U|boundary)
    if boundary.bit_count() <= 3 and free:
        # The old seed is strongly 3-connected, so every such cut uses
        # three old deletions. A fourth-connection failure occurs iff
        # the new vertices can all be placed without any crossing.
        assert boundary.bit_count()==3
        old_zero += 1
        bridge = []
        for z in range(3):
            h = pool.id()
            cnf.extend([[-h,hit(0,U,z)],[-h,hit(1,free,z)]])
            bridge.append(h)
        cnf.append(bridge)
    if not 1 <= boundary.bit_count() <= 4:
        continue
    for y in bits(boundary & ~twice):
        x, = [i for i in bits(U) if R[i] & (1<<y)]
        mandatory = boundary ^ (1<<y)
        for k in range(4-mandatory.bit_count()):
            for ex in combinations(bits(free),k):
                S = mandatory | mask(ex)
                W = V ^ (S|U)
                c = pool.id()
                choices[x,y].append(c)
                bridges = [(hit(0,U,z),hit(1,W,z)) for z in range(3)]
                for excess in combinations(bridges,4-S.bit_count()):
                    cnf.append([-c]+[-v for pair in excess for v in pair])
g = {}
for e,cs in choices.items():
    g[e] = pool.id()
    cnf.append([-g[e]]+cs)
with ITotalizer(lits=[-i for i in g.values()],ubound=12,top_id=pool.top) as tot:
    cnf.extend(tot.cnf.clauses)
    rhs = list(tot.rhs)
print("zero-crossing old cuts imposed for strong 4-connectivity:",old_zero,flush=True)

ALL = (1<<17)-1
SS = [mask(c) for d in range(4) for c in combinations(range(17),d)]
def reach(r,x,S):
    seen = todo = 1<<x
    while todo:
        v = todo & -todo
        todo ^= v
        fresh = r[v.bit_length()-1] & ~(S|seen)
        seen |= fresh
        todo |= fresh
    return seen

def inspect(model):
    pos = set(model)
    r = R.copy()+[0,0,0]
    for i in range(14):
        for z in range(3):
            if a[i][z] in pos: r[i] |= 1<<(14+z)
            if b[i][z] in pos: r[14+z] |= 1<<i
    rev = [mask(i for i,v in enumerate(r) if v & (1<<j)) for j in range(17)]
    assert all(min(u.bit_count(),v.bit_count())>=4 and
               max(u.bit_count(),v.bit_count())>4 for u,v in zip(r,rev))
    passed = 0
    for S in SS:
        x = next(bits(ALL^S))
        passed += (reach(r,x,S)==ALL^S and reach(rev,x,S)==ALL^S)
    assert passed==834 and sum(v.bit_count() for v in r)==77
    missing = []
    for x,v in enumerate(r):
        for y in bits(v):
            rr = r.copy()
            rr[x] ^= 1<<y
            if not any(not S & ((1<<x)|(1<<y)) and not reach(rr,x,S) & (1<<y)
                       for S in SS):
                missing.append((x,y))
    badold = [e for e in missing if max(e)<14]
    print("verified connectivity",passed,"/834; sole-crossing cuts: old",
          49-len(badold),"/49, total",77-len(missing),"/77; old removable",
          badold,"; row masks",r,flush=True)
    return len(badold)

with Solver(name='cadical195',bootstrap_with=cnf) as solver:
    assert solver.solve()
    best = inspect(solver.get_model())
    proven_lower = 1  # all 49 already UNSAT without imposing connectivity
    for d in [3,1,2,4,5,6,8,10,12]:
        if d>=best or d<proven_lower:
            continue
        solver.conf_budget(60000)
        ans = solver.solve_limited(assumptions=[-rhs[d]])
        print("at most",d,"old arcs without a cut:",
              {True:"SAT",False:"UNSAT",None:"budget reached"}[ans],flush=True)
        if ans is True:
            num = inspect(solver.get_model())
            assert num<=d
            best = min(best,num)
        elif ans is False:
            proven_lower = max(proven_lower,d+1)
    print("exactly verified interval for minimum removable old arcs among strong completions:",
          proven_lower,best,flush=True)
```
