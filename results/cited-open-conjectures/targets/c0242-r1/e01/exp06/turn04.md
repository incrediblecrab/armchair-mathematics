```python
from itertools import combinations
from functools import lru_cache
from math import comb, prod
from collections import Counter
import signal
from time import monotonic
import sympy as sp

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

def lin(v,b):
    return [b*v[0], *(x+b*y for x,y in zip(v,v[1:])), v[-1]]

def table(A,d,scale):
    # A=scale*a, Y=scale*X. Multiply all terms by the same nonzero scale.
    v = [1]
    for j in range(d):
        v = lin(v,A+scale*(j+1))
    T = []
    for j in range(d+1):
        u = A+scale*j
        w = lin(v,-(2*u*u//scale))
        T.append(w if j%2==0 else [-x for x in w])
        if j<d:
            b = A+scale*(j+1)
            q = [v[-1]]
            for x in v[-2:0:-1]:
                q.append(x-b*q[-1])
            assert v[0] == b*q[-1]
            v = lin(q[::-1], -u)
    return T

def shapes(r,d):
    g = r-1
    for mid in combinations(range(g,d-g+1),r-2):
        J = (0,*mid,d)
        if all(y-x>=g for x,y in zip(J,J[1:])):
            yield J

def getpoly(T,J):
    v = list(map(sum,zip(*(T[j] for j in J))))
    while v and v[-1]==0:
        v.pop()
    return v

@lru_cache(None)
def rows(m,step):
    return [[-(-step)**(j-i)*comb(j,i) for j in range(i+1,m+1)] for i in range(m)]

def diffpoly(v,step):
    return [sum(x*y for x,y in zip(v[i+1:],w)) for i,w in enumerate(rows(len(v)-1,step))]

X = sp.Symbol("X")
def poly(v):
    if fmpz_poly is not None:
        return fmpz_poly(v)
    return sp.Poly.from_list(v[::-1],X,domain=sp.ZZ)

def nullity(v,m,step):
    # Nullity of the fixed-size Sylvester matrix: affine gcd plus
    # the common root at infinity caused by simultaneous degree drop.
    if not v:
        return 2*m-1
    if len(v)==1:
        return m
    g = poly(v).gcd(poly(diffpoly(v,step)))
    return m-(len(v)-1)+int(g.degree())

def res(v,m):
    if len(v)!=m+1:
        return 0
    return int(poly(v).resultant(poly(diffpoly(v,1))))

def diagonal(vals):
    diag = []
    while vals:
        diag.append(vals[-1])
        vals = [y-x for x,y in zip(vals,vals[1:])]
    while diag and not diag[-1]:
        diag.pop()
    return diag

def sign_ok(u):
    return bool(u and u[0] and (all(x>=0 for x in u) or all(x<=0 for x in u)))

def shift_diag(u,b):
    w = [comb(b+j-1,j) for j in range(len(u))]
    return [sum(x*y for x,y in zip(u[i:],w)) for i in range(len(u))]

class Budget(Exception):
    pass
def stop(sig,frame):
    raise Budget
signal.signal(signal.SIGALRM,stop)
signal.setitimer(signal.ITIMER_REAL,160)
start = monotonic()
print("backend", "FLINT" if fmpz_poly else "SymPy",flush=True)
stats = {3:Counter(),4:Counter()}
missing = []
try:
    for r, hi in [(3,26),(4,26)]:
        for d in range(16,hi+1):
            D = (d+2)*(d+1)
            neg = [(A,table(A//2,d,1) if A%2==0 else table(A,d,2))
                   for A in range(-2*d-2,1)]
            @lru_cache(None)
            def pos(t):
                return table(t,d,1)
            degrees = []
            for J in shapes(r,d):
                # Coefficients in a have degree <= d+2.
                m = max(len(getpoly(pos(t),J)) for t in range(1,d+4))-1
                L = (m-1)*(d+2)+m*(d+1)-m*(m-1)
                factors = []
                for A,T in neg:
                    step = 1 if A%2==0 else 2
                    e = nullity(getpoly(T,J),m,step)
                    if e:
                        factors.append((step,A//2 if step==1 else A,e))
                # Matrix nullity e at a=t forces order at least e in its
                # determinant. Each listed primitive linear factor therefore
                # divides the resultant over ZZ to its stated multiplicity.
                B = L-sum(e for _,_,e in factors)
                assert 0<=B<=D
                vals = []
                for t in range(1,B+3):
                    raw = res(getpoly(pos(t),J),m)
                    den = prod((s*t-b)**e for s,b,e in factors)
                    val,rem = divmod(raw,den)
                    assert rem==0
                    vals.append(val)
                u = diagonal(vals)
                assert len(u)<=B+1
                t0 = B+2
                if sign_ok(u) or sign_ok(shift_diag(u,2**20+1-t0)):
                    stats[r]["certified"] += 1
                else:
                    missing.append(J)
                degrees.append((B,len(u)-1))
            print("packets",r,"span",d,"shapes",len(degrees),
                  "max reduced bound/actual degree",tuple(map(max,zip(*degrees))),
                  "all-translate certificates this run",{k:dict(v) for k,v in stats.items()},
                  "unresolved",missing[:5],"seconds",round(monotonic()-start,1),flush=True)
            pos.cache_clear()
except Budget:
    print("budget reached at",r,d,J,flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
print("certified in addition to spans <=15:",{k:dict(v) for k,v in stats.items()},
      "unresolved processed shapes:",missing,flush=True)
```
