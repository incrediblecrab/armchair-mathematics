```python
from itertools import combinations
from math import comb
from time import monotonic
import signal
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_resultant

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

def lin(v, b):
    return [b*v[0], *(x+b*y for x,y in zip(v,v[1:])), v[-1]]

def terms(a, d):
    v = [1]
    for j in range(d):
        v = lin(v, a+j+1)
    T = []
    for j in range(d+1):
        w = lin(v, -2*(a+j)**2)
        T.append(w if j%2 == 0 else [-x for x in w])
        if j < d:
            b = a+j+1
            q = [v[-1]]
            for x in v[-2:0:-1]:
                q.append(x-b*q[-1])
            assert v[0] == b*q[-1]
            v = lin(q[::-1], -a-j)
    return T

def shapes(d):
    for r,gap in ((3,2),(4,3)):
        for mid in combinations(range(gap,d-gap+1),r-2):
            J = (0,*mid,d)
            if all(y-x >= gap for x,y in zip(J,J[1:])):
                yield J

def polynomial(T,J):
    v = list(map(sum,zip(*(T[j] for j in J))))
    while v and v[-1] == 0:
        v.pop()
    return v

X = sp.Symbol("X")
observed = {}
for d in range(4,27):
    v = polynomial(terms(1,d),(0,2,d))
    P = sp.Poly.from_list(v[::-1],X,domain=ZZ)
    G = P.gcd(P.shift(-1)).primitive()[1]
    assert P.eval(2) == P.eval(3) == 0
    key = str(G.as_expr())
    observed[key] = observed.get(key,0)+1
print("GCDs for S=(1,3,c), 5<=c<=27:",observed,flush=True)

def resultant(v, m, shift_rows):
    if len(v) != m+1:
        return 0
    # q = P(X)-P(X-1), ascending order.
    q = [sum(b*c for b,c in zip(v[i+1:],row)) for i,row in enumerate(shift_rows)]
    assert q[-1] == m*v[-1]
    if fmpz_poly is not None:
        return int(fmpz_poly(v).resultant(fmpz_poly(q)))
    return int(dup_resultant(list(map(ZZ,v[::-1])),list(map(ZZ,q[::-1])),ZZ))

def right_diag(v):
    u = []
    while v:
        u.append(v[-1])
        v = [y-x for x,y in zip(v,v[1:])]
    while u and u[-1] == 0:
        u.pop()
    return u

def sign_certificate(u):
    return bool(u and u[0] and
                (all(x >= 0 for x in u) or all(x <= 0 for x in u)))

def shift_diag(u, b):
    w = [comb(b+j-1,j) for j in range(len(u))]
    return [sum(x*y for x,y in zip(u[i:],w)) for i in range(len(u))]

class Budget(Exception):
    pass
def stop(sig, frame):
    raise Budget
signal.signal(signal.SIGALRM,stop)
signal.setitimer(signal.ITIMER_REAL,100)
start = monotonic()
done = [0,0]
unresolved = []
try:
    for d in range(4,16):
        # P and q have total degrees <= d+2 and d+1 in (a,X).
        # For m=deg_X P <= d+1 the Sylvester bound on deg_a R is
        # (m-1)(d+2)+m(d+1)-m(m-1) <= D.
        D = (d+2)*(d+1)
        tables = [terms(a,d) for a in range(D+1)]
        stats = {3:[0,0],4:[0,0]}
        for J in shapes(d):
            vs = [polynomial(T,J) for T in tables]
            m = max(map(len,vs))-1
            assert m >= 2
            rows = [[(-1)**(j-i+1)*comb(j,i) for j in range(i+1,m+1)]
                    for i in range(m)]
            u = right_diag([resultant(v,m,rows) for v in vs])
            if sign_certificate(u):
                k = 0
            elif sign_certificate(shift_diag(u,2**20+1-D)):
                k = 1
            else:
                unresolved.append(J)
                continue
            # One-sign backward differences at t imply R(t+h) != 0
            # for all integral h>=0 by the backward Newton formula.
            stats[len(J)][k] += 1
            done[len(J)-3] += 1
        print("span",d,"certified [tail from D, tail from 2^20+1]",stats,
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
except Budget:
    print("time budget at span",d,flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
print("certified shapes for every a>2^20 (triples, quadruples):",done,
      "unresolved among processed shapes:",unresolved,flush=True)
```
