```python
from math import comb
from functools import cache
from itertools import product
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return c

@cache
def grow(n,i):
    v = 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        v += comb(k+1,j+1)
    return v

pool = IDPool()
one = pool.id()
clauses = [[one]]
def add(*xs):
    if one not in xs:
        clauses.append([x for x in xs if x != -one])

def lit(row,t):
    return one if t <= 0 else row[t-1] if t <= len(row) else -one

def constrain_growth(rows):
    for i,(r,s) in enumerate(zip(rows,rows[1:])):
        for a in range(len(r)+1):
            bound = (len(s) if a else 0) if i == 0 else grow(a,i)-int(i>=3 and a>0)
            add(lit(r,a+1),-lit(s,bound+1))

def profile(name,ds):
    rows = [[pool.id((name,k,t)) for t in range(1,c+1)] for k,c in enumerate(ci(ds))]
    for r in rows:
        for x,y in zip(r,r[1:]):
            add(-y,x)
    constrain_growth(rows)
    constrain_growth([[-x for x in reversed(r)] for r in reversed(rows)])
    return rows

def row(p,k):
    return p[k] if 0 <= k < len(p) else []

def le(p,q):
    for k,r in enumerate(p):
        for t,x in enumerate(r,1):
            add(-x,lit(row(q,k),t))

def exactsum(z,x,y):
    for a,b in product(range(len(x)+1),range(len(y)+1)):
        add(-lit(x,a),-lit(y,b),lit(z,a+b))
        add(lit(x,a+1),lit(y,b+1),-lit(z,a+b+1))

# n counts the linear factors already coloned; j counts the quadric.
# Seek a witness invariant under interchanging L and M (not a restriction
# one can use to prove nonexistence).
X = {}
E = {}
for n,j in product(range(3),range(2)):
    e = 4-n-2*j
    if not e:
        X[n,j] = []
        continue
    p = X[n,j] = profile(('X',n,j),(e,4,4,4))
    for k in range(e):
        add(lit(p[k],comb(3+k,3)))

for (n,j),p in X.items():
    for d,child in [(1,(n+1,j)),(2,(n,j+1))]:
        if child not in X:
            continue
        q = X[child]
        r = E[n,j,d] = profile(('E',n,j,d),(d,4,4,4)) if q else p
        le(q,p)
        for k in range(13):
            exactsum(row(p,k),row(r,k),row(q,k-d))

# For a fixed trace factor, enlarging the colon set gives a quotient.
for (n,j,d),r in E.items():
    for nn,jj in [(n+1,j),(n,j+1)]:
        if (nn,jj,d) in E:
            le(E[nn,jj,d],r)

A = X[0,0]
add(-lit(A[4],16))
clauses.extend(CardEnc.equals([x for r in A for x in r],101,
                              vpool=pool,encoding=EncType.cardnetwrk).clauses)
print("symmetric six-order model:",pool.top,"variables,",len(clauses),"clauses",flush=True)
with Solver(name='cadical153',bootstrap_with=clauses) as solver:
    found = solver.solve()
    print("feasible:",found,flush=True)
    if found:
        model = {x for x in solver.get_model() if x>0}
        def hf(p):
            return tuple(sum(x in model for x in r) for r in p)
        def check(h,ds):
            c = ci(ds)
            assert all(0<=a<=b for a,b in zip(h,c))
            for v in [h,tuple(b-a for a,b in zip(h,c))[::-1]]:
                assert all((a or not b) if i==0 else b<=grow(a,i)-int(i>=3 and a>0)
                           for i,(a,b) in enumerate(zip(v,v[1:])))
        for (n,j),p in X.items():
            h = hf(p)
            if p: check(h,(4-n-2*j,4,4,4))
            print("colon",n,j,"length",sum(h),"h",h)
        for (n,j,d),p in E.items():
            h = hf(p)
            check(h,(d,4,4,4))
            z = hf(X[n,j])
            y = hf(X[n+(d==1),j+(d==2)])
            at = lambda v,k: v[k] if 0<=k<len(v) else 0
            assert all(at(z,k)==at(h,k)+at(y,k-d) for k in range(15))
            print("trace",n,j,d,"length",sum(h),"h",h)
        assert sum(hf(A))==101 and hf(A)[:4]==(1,4,10,20) and hf(A)[4]<=15
```
