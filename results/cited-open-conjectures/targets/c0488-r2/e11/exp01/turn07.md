```python
from math import comb
from functools import cache
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

@cache
def ci(ds):
    c = [1]
    for d in ds:
        p = [0]*(len(c)+d-1)
        for i,a in enumerate(c):
            for j in range(d):
                p[i+j] += a
        c = p
    return tuple(c)

@cache
def up(i,a):
    if i == 0:
        return 4 if a else 0
    z = 0
    n = a
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        z += comb(k+1,j+1)
        n -= comb(k,j)
    return z-int(i>=3 and a>0)

# Independent finite-domain encoding: an atom is equality, not a threshold.
P = IDPool()
true = P.id()
F = [[true]]
def forbid(*atoms):
    if -true not in atoms:
        F.append([-a for a in dict.fromkeys(atoms) if a != true])

def domain(n):
    r = tuple(P.id() for _ in range(n+1))
    F.append(list(r))
    # Linear-size at-most-one, via prefix indicators.
    prev = -true
    for x in r[:-1]:
        nxt = P.id()
        F.extend([[-x,nxt],[-prev,nxt],[-x,-prev]])
        prev = nxt
    F.append([-r[-1],-prev])
    return r

zero = (true,)
def row(p,i):
    return p[i] if 0<=i<len(p) else zero

def transitions(p,guard=()):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a,x in enumerate(r):
            for y in s[up(i,a)+1:]:
                forbid(*guard,x,y)

def residual(p,c):
    return [tuple(row(p,i)[a] if a<len(row(p,i)) else -true
                  for a in range(cap,-1,-1))
            for i,cap in reversed(tuple(enumerate(c)))]

def deficit(flagrow,full):
    z = P.id()
    for a,x in enumerate(flagrow):
        forbid(x, -z if a<full else z)
    return z

def supplementary(v):
    for s,x in enumerate(v[1]):
        if not s:
            continue
        for d in (2,3):
            c = ci((d,)+(4,)*(s-1))
            guard = (x,deficit(v[d],comb(s+d-1,d)))
            for i,r in enumerate(v):
                for a in r[(c[i] if i<len(c) else 0)+1:]:
                    forbid(*guard,a)
            transitions(residual(v,c),guard)

def deg(u):
    return (u&3).bit_count()+2*int(bool(u&4))

E, splits = {},set()
for order in ((1,2,4),(4,2,1)):
    for i in range(3):
        u = sum(order[:i])
        for j in range(i+1,4):
            t = sum(order[i:j])
            if (u,t) not in E:
                c = ci((deg(t),4,4,4))
                p = E[u,t] = [domain(n) for n in c]
                v = residual(p,c)
                transitions(p)
                transitions(v)
                supplementary(v)
            for k in range(i+1,j):
                splits.add((u,sum(order[i:k]),sum(order[k:j])))
for u,t,w in splits:
    z,p,q = E[u,t|w],E[u,t],E[u|t,w]
    for k,r in enumerate(z):
        for i,x in enumerate(row(p,k)):
            for j,y in enumerate(row(q,k-deg(t))):
                forbid(x,y,-r[i+j] if i+j<len(r) else true)
for (u,t),p in E.items():
    for (v,w),q in E.items():
        if (u,t)==(v,w) or (u&v)!=u or (t&w)!=w:
            continue
        for k,r in enumerate(q):
            for a,x in enumerate(r):
                for y in row(p,k)[:a]:
                    forbid(x,y)

A = E[0,7]
for i in range(4):
    F.append([A[i][comb(i+3,3)]])
holes = []
for r in A:
    for t in range(1,len(r)):
        holes.append(deficit(r,t))
total = ITotalizer(lits=holes,ubound=len(holes)-1,top_id=P.top)
F.extend(total.cnf.clauses)
print("independent equality encoding:",len(E),"nodes",len(splits),"splits",
      len(F),"clauses",flush=True)
with Solver(name='glucose42',bootstrap_with=F) as solver:
    for rank in (15,14,13,16):
        lo,hi = 0,130
        budget = [-x for x in A[4][rank+1:]]
        def feasible(k):
            return solver.solve(assumptions=budget+([-total.rhs[len(holes)-k]] if k else []))
        assert not feasible(hi)
        while hi-lo>1:
            mid = (lo+hi)//2
            if feasible(mid):
                lo = mid
            else:
                hi = mid
        assert feasible(lo)
        m = set(solver.get_model())
        h = tuple(next(a for a,x in enumerate(r) if x in m) for r in A)
        assert sum(h)==lo
        print("h_A(4) <=",rank,": max relaxed length",lo,
              "first infeasible length",hi,"maximizing h",h,flush=True)
total.delete()
```
