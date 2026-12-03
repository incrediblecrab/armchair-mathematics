```python
from itertools import combinations
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
from pysat.solvers import Solver

R = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
V = (1 << 14) - 1
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
def mask(it):
    return sum(1 << i for i in it)

pool = IDPool()
C = []
def card(v,k,fn,cond=None):
    clauses = fn(lits=v,bound=k,vpool=pool).clauses
    C.extend(clauses if cond is None else [[-cond]+c for c in clauses])
def light(v,k):
    p = pool.id()
    card(v,k,CardEnc.atmost,p)
    return p

A = [[pool.id() for _ in range(3)] for i in R]
B = [[pool.id() for _ in range(3)] for i in R]
lo,li = [],[]
for i,r in enumerate(R):
    din = sum((s>>i)&1 for s in R)
    card(A[i]+B[i],2,CardEnc.equals)
    C.append(A[i] if r.bit_count()==3 else B[i])
    lo.append(light(A[i],4-r.bit_count()))
    li.append(light(B[i],4-din))
for z in range(3):
    ai,bi = [v[z] for v in A],[v[z] for v in B]
    card(ai,4,CardEnc.atleast)
    card(bi,4,CardEnc.atleast)
    card(ai+bi,9,CardEnc.atleast)
    li.append(light(ai,4))
    lo.append(light(bi,4))
cols = [[v[i][z] for i in range(14) for v in (A,B)] for z in range(3)]
for left,right in zip(cols,cols[1:]):
    p = pool.id()
    C.append([p])
    for l,r in zip(left,right):
        q = pool.id()
        C.extend([[-p,l,-r],[-p,l,r,q],[-p,-l,-r,q]])
        p = q

hit_cache = {}
def hit(side,m,z):
    key = side,m,z
    if key not in hit_cache:
        h = hit_cache[key] = pool.id()
        v = [(A if side==0 else B)[i][z] for i in bits(m)]
        C.extend([[-l,h] for l in v])
        C.append([-h]+v)
    return hit_cache[key]

old = {(i,j):[] for i,r in enumerate(R) for j in bits(r)}
new = {(i,14+z):[] for i in range(14) for z in range(3)}
new.update({(14+z,i):[] for i in range(14) for z in range(3)})
for U in range(1,V):
    boundary = twice = 0
    for i in bits(U):
        twice |= boundary & R[i]
        boundary |= R[i]
    boundary &= ~U
    free = V & ~(U|boundary)
    if boundary.bit_count()<=3 and free:
        assert boundary.bit_count()==3
        W = free
        bridges = []
        for z in range(3):
            h = pool.id()
            a,b = hit(0,U,z),hit(1,W,z)
            C.extend([[-h,a],[-h,b],[-a,-b,h]])
            bridges.append(h)
        C.append(bridges)
        # A critical contact with two nonempty OLD shores must be the
        # only crossing added to one of these old zero-crossing cuts.
        for z in range(3):
            for side,m in ((0,U),(1,W)):
                p = pool.id()
                for zz in range(3):
                    if z!=zz:
                        C.append([-p,-bridges[zz]])
                neighborhood = [(A if side==0 else B)[i][z] for i in bits(m)]
                for l,r in combinations(neighborhood,2):
                    C.append([-p,-l,-r])
                for i in bits(m):
                    e = (i,14+z) if side==0 else (14+z,i)
                    new[e].append(p)
    if not 1<=boundary.bit_count()<=4:
        continue
    for y in bits(boundary & ~twice):
        x, = [i for i in bits(U) if (R[i]>>y)&1]
        req = boundary ^ (1<<y)
        for k in range(4-req.bit_count()):
            for ex in combinations(bits(free),k):
                S = req | mask(ex)
                W = V ^ (U|S)
                p = pool.id()
                old[x,y].append(p)
                pairs = [(hit(0,U,z),hit(1,W,z)) for z in range(3)]
                for excess in combinations(pairs,4-S.bit_count()):
                    C.append([-p]+[-v for pair in excess for v in pair])

bad = []
for (x,y),opts in list(old.items())+list(new.items()):
    m = pool.id()
    bad.append(m)
    clause = [m,lo[x],li[y]] + opts
    if x>=14:
        clause.append(-B[y][x-14])
    if y>=14:
        clause.append(-A[x][y-14])
    # If one old shore is empty, the independent new vertices on its
    # side force degree four at the new endpoint of the sole crossing.
    C.append(clause)
with ITotalizer(lits=bad,ubound=17,top_id=pool.top) as t:
    C.extend(t.cnf.clauses)
    rhs = list(t.rhs)

ALL=(1<<17)-1
SS=[mask(c) for d in range(4) for c in combinations(range(17),d)]
def reach(r,x,S):
    seen = todo = 1<<x
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = r[b.bit_length()-1] & ~(seen|S)
        seen |= fresh
        todo |= fresh
    return seen
def inspect(model):
    pos=set(model)
    r=R.copy()+[0,0,0]
    for i in range(14):
        for z in range(3):
            if A[i][z] in pos: r[i] |= 1<<(14+z)
            if B[i][z] in pos: r[14+z] |= 1<<i
    rev=[mask(i for i,v in enumerate(r) if v&(1<<j)) for j in range(17)]
    assert sum(v.bit_count() for v in r)==77
    assert all(min(u.bit_count(),v.bit_count())>=4 and
               max(u.bit_count(),v.bit_count())>4 for u,v in zip(r,rev))
    for S in SS:
        x=next(bits(ALL^S))
        assert reach(r,x,S)==reach(rev,x,S)==ALL^S
    removable=[]
    for x,v in enumerate(r):
        for y in bits(v):
            rr=r.copy()
            rr[x]^=1<<y
            if not any(not S&((1<<x)|(1<<y)) and not reach(rr,x,S)&(1<<y) for S in SS):
                removable.append((x,y))
    print("verified 834/834; critical old, new, total:",
          49-sum(max(e)<14 for e in removable),28-sum(max(e)>=14 for e in removable),
          77-len(removable),"row masks:",r,"removable:",removable,flush=True)
    return len(removable)

# The preceding exact old-arc optimization gives lower bound 3, and its
# directly tested attaining graph gives upper bound 17 on total removals.
lb,ub = 3,17
with Solver(name='cadical195',bootstrap_with=C) as s:
    for d in (10,7,13,5,8,11,14,4,6,9,12,15,16,3):
        if not lb<=d<ub:
            continue
        s.conf_budget(18000)
        ans=s.solve_limited(assumptions=[-rhs[d]])
        print("at most",d,"removable among all 77:",
              {True:"SAT",False:"UNSAT",None:"budget reached"}[ans],flush=True)
        if ans is True:
            num=inspect(s.get_model())
            assert num<=d
            ub=num
        elif ans is False:
            lb=d+1
    print("certified interval for best total critical among strong completions:",
          77-ub,77-lb,flush=True)
```
