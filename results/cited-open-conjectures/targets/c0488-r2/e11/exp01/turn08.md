```python
from math import comb
from itertools import permutations, product
from functools import cache
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def bound(i,a):
    if i == 0:
        return 4 if a else 0
    n, b = a, 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        b += comb(k+1,j+1)
    return b-int(i>=3 and a>0)

P = IDPool()
T = P.id()
F = [[T]]
sw = {s:P.id() for s in ("embedding","one","pair")}
def clause(*xs):
    s = set(xs)
    if T not in s and not any(-x in s for x in s):
        F.append(sorted(s-{-T}))

def row(p,k):
    return p[k] if 0<=k<len(p) else ()

def ge(r,t):
    return T if t<=0 else r[t-1] if t<=len(r) else -T

def growth(p,g=()):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a in range(len(r)+1):
            clause(*g,ge(r,a+1),-ge(s,bound(i,a)+1))

def reflect(p,c):
    return [tuple(-ge(row(p,k),a) for a in range(v,0,-1))
            for k,v in reversed(tuple(enumerate(c)))]

def caplink(p,ds,g):
    if T in g:
        return
    c = ci(ds)
    for k,r in enumerate(p):
        clause(*g,-ge(r,(c[k] if k<len(c) else 0)+1))
    growth(reflect(p,c),g)

def supplements(p):
    for s in range(1,len(p[1])+1):
        g = (-ge(p[1],s),ge(p[1],s+1))
        caplink(p,(4,)*s,g+(-sw["embedding"],))
        for d in (2,3):
            caplink(p,(d,)+(4,)*(s-1),
                    g+(-sw["one"],ge(row(p,d),comb(s+d-1,d))))
        if s < 2:
            continue
        N = comb(s+1,2)
        regular = P.id()
        r = row(p,2)
        caplink(p,(2,2)+(4,)*(s-2),
                g+(-sw["pair"],ge(r,N-1),-regular))
        c = ci((4,)*(s-1))
        for t in range(2,N+1):
            guard = g+(-sw["pair"],ge(r,N-t+1),regular)
            if t>s:
                clause(*guard)
                break
            b = ci((4,)*(s-t))
            for k,rr in enumerate(p):
                m = (c[k] if k<len(c) else 0)+(b[k-1] if 1<=k<=len(b) else 0)
                clause(*guard,-ge(rr,m+1))

def wt(mask):
    return (mask&3).bit_count()+2*int(bool(mask&4))

E, splits = {},set()
for o in permutations((1,2,4)):
    for i in range(3):
        u = sum(o[:i])
        for j in range(i+1,4):
            t = sum(o[i:j])
            if (u,t) not in E:
                c = ci((wt(t),4,4,4))
                p = E[u,t] = [tuple(P.id() for _ in range(v)) for v in c]
                for r in p:
                    for x,y in zip(r,r[1:]):
                        clause(-y,x)
                for h in (p,reflect(p,c)):
                    growth(h)
                    supplements(h)
            for k in range(i+1,j):
                splits.add((u,sum(o[i:k]),sum(o[k:j])))
for u,t,w in sorted(splits):
    z,p,q = E[u,t|w],E[u,t],E[u|t,w]
    for k,r in enumerate(z):
        a,b = row(p,k),row(q,k-wt(t))
        for i,j in product(range(len(a)+1),range(len(b)+1)):
            clause(-ge(a,i),-ge(b,j),ge(r,i+j))
            clause(ge(a,i+1),ge(b,j+1),-ge(r,i+j+1))
for (u,t),p in E.items():
    for (v,w),q in E.items():
        if (u,t)!=(v,w) and (u&v)==u and (t&w)==w:
            for k,r in enumerate(q):
                for i,x in enumerate(r,1):
                    clause(-x,ge(row(p,k),i))

A = E[0,7]
for k in range(4):
    clause(ge(A[k],comb(3+k,3)))
clause(-ge(A[4],16))
bits = [x for r in A for x in r]
tot = ITotalizer(lits=[-x for x in bits],ubound=len(bits)-1,top_id=P.top)
F.extend(tot.cnf.clauses)
print(len(E),"shared intervals;",len(splits),"split identities;",len(F),"clauses",flush=True)
with Solver(name='cadical153',bootstrap_with=F) as solver:
    for on in ((),("one",),("embedding","one","pair")):
        ass = [x if s in on else -x for s,x in sw.items()]
        def test(n):
            return solver.solve(assumptions=ass+[-tot.rhs[len(bits)-n]])
        lo,hi = 85,137
        assert test(lo)
        while test(hi):
            hi += 15
        while hi-lo>1:
            mid = (lo+hi)//2
            if test(mid):
                lo = mid
            else:
                hi = mid
        assert test(lo)
        m = set(solver.get_model())
        h = tuple(sum(x in m for x in r) for r in A)
        print("extra links:",on,"exact relaxed maximum",lo,"h",h,flush=True)
        assert sum(h)==lo
tot.delete()
```
