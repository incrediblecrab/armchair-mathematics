```python
from functools import cache
from itertools import product
from math import comb, factorial
from collections import Counter
from time import monotonic
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

@cache
def gb(q,n,k):
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

@cache
def fh(q,c,a,b,R):
    if R == 0:
        return (1,), (1,)
    rows = [[0]*(r+1) for r in range(R)]
    for i,j,k in product(range(c+1),range(a+1),range(b+1)):
        r = i+j+k
        if r >= R:
            continue
        n = gb(q,c,i)*gb(q,a,j)*gb(q,b,k)*q**((c-i)*(j+k))
        f = fh(q,i,min(j,k),max(j,k),r)[0]
        for h,v in enumerate(f):
            rows[r][h] += n*v
    F, C = [0]*(R+1), [0]*(R+1)
    for r,row in enumerate(rows):
        d = R-r
        for e,v in enumerate(row):
            u = (-1)**d*v
            C[e+d] += u
            for l in range(d+1):
                F[e+l] -= u
    H = [v+w for v,w in zip(F,C)]
    assert H.pop() == 0 and H == H[::-1]
    return tuple(F),tuple(H)

def gam(q,c,a,b,R):
    H = fh(q,c,a,b,R)[1]
    n = R-1
    G = []
    for k in range(n//2+1):
        G.append(H[k] - sum(v*comb(n-2*j,k-j) for j,v in enumerate(G)))
    return G

def trim(p):
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p

def interp(values):
    # Return the monomial coefficients in u, from values at u=0,1,...
    v, newton, fac = list(values), [], 1
    while v:
        a,r = divmod(v[0],fac)
        assert not r
        newton.append(a)
        v = [y-x for x,y in zip(v,v[1:])]
        fac *= len(newton)
    trim(newton)
    p = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        old = p
        p = [0]+old
        for i,v in enumerate(old):
            p[i] -= j*v
        p[0] += newton[j]
    return p

def ev(p,q):
    y = 0
    for v in reversed(p):
        y = y*q+v
    return y

def shift(p,k):
    return [sum(comb(j,i)*v*k**(j-i) for j,v in enumerate(p) if j>=i)
            for i in range(len(p))]

def disc(g):
    assert g[-1] != 0
    return int(dup_discriminant([sp.ZZ(v) for v in reversed(g)],sp.ZZ))

def positive_on_ray(p):
    return p[0]>0 and min(p)>=0

qvar = sp.Symbol("q")
def expr(p):
    return sp.Poly.from_list(p[::-1],qvar).as_expr()

cases = sorted((R,c,a,b) for c in range(1,4) for a in range(1,6)
               for b in range(a,6) for R in range(max(5,c+a+b-2),c+a+b+1))
ok = Counter()
unresolved = []
summary = {}
start = monotonic()
for R,c,a,b in cases:
    # D(c,a,b) bounds the q-degree of every chain multiplicity:
    # D(c,a,b)-D(i,j,k)-deg(flat multiplicity)
    # = C(c-i,2)+C(a-j,2)+C(b-k,2)+c*(a+b-j-k).
    D = comb(c,2)+comb(a,2)+comb(b,2)+c*(a+b)
    G = [interp(col) for col in zip(*(gam(n,c,a,b,R) for n in range(D+1)))]
    assert [ev(p,64) for p in G] == gam(64,c,a,b,R)
    d = (R-1)//2
    assert len(G)==d+1 and all(ev(p,2)>0 for p in G)
    m = min(next(i for i,v in enumerate(p) if v) for p in G)
    A = [p[m:] for p in G]  # remove q^m, a unit on the test interval
    L = max(len(p)-1 for p in A)
    N = (2*d-2)*L  # discriminant is homogeneous of degree 2d-2
    vals = [disc([ev(p,n) for p in A]) for n in range(2,N+3)]
    delta = interp(vals)  # variable u=q-2
    assert ev(delta,N+1) == disc([ev(p,N+3) for p in A])
    cert = (shift(A[0],2),shift(A[-1],2),delta)
    simple = all(positive_on_ray(p) for p in cert)
    if simple:
        ok[R] += 1
    else:
        unresolved.append((c,a,b,R))
        print("needs isolation",(c,a,b,R),"minima",*[min(p) for p in cert],flush=True)
    stats = summary.setdefault(R,[0,0,0])
    stats[:] = [max(stats[0],D),max(stats[1],L),max(stats[2],len(delta)-1)]
    if (c,a,b,R) == (1,1,3,5):
        print("symbolic example (c,a,b,R)",(c,a,b,R),"removed power",m,
              "A0,A1,A2",*[sp.factor(expr(p)) for p in A],
              "discriminant",sp.factor(expr(shift(delta,-2))),flush=True)
    if (R,c,a,b) == max(z for z in cases if z[0]==R):
        print("rank",R,"certified/total",ok[R],sum(z[0]==R for z in cases),
              "max D,L,disc degree",stats,"seconds",round(monotonic()-start,1),flush=True)
print("all-q certified",sum(ok.values()),"of",len(cases),"unresolved",unresolved)
```
