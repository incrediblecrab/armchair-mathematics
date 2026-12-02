```python
from functools import cache
from itertools import accumulate
from math import comb
import sympy as sp

t = sp.Symbol("t")

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def ax(z, a, p):
    for i, v in enumerate(p):
        z[i] += a*v

def geometric(p, k):
    s = (0, *accumulate(p))
    return tuple(s[min(i+1, len(p))] - s[max(0, i-k)] for i in range(len(p)+k))

def gamma(h):
    m = len(h)-1
    g = []
    for j in range(m//2+1):
        g.append(h[j]-sum(v*C(m-2*i,j-i) for i,v in enumerate(g)))
    assert all(v == sum(a*C(m-2*i,j-i) for i,a in enumerate(g)) for j,v in enumerate(h))
    return tuple(g)

@cache
def eul(k):
    if k <= 1:
        return (1,)
    p = eul(k-1)
    return tuple((j+1)*(p[j] if j<len(p) else 0) +
                 (k-j)*(p[j-1] if j else 0) for j in range(k))

@cache
def bool_aug(k):
    p = [1]+[0]*k
    for i in range(1,k+1):
        for j,v in enumerate(eul(i)):
            p[j+1] += C(k,i)*v
    return tuple(p)

@cache
def exc_aug(c,b):
    # F* of L(U_{c-1,c}) times a Boolean lattice of rank b.
    k = c-1+b
    p = [0]*(k+1)
    for l in range(k):
        count = sum(C(c,a)*C(b,l-a) for a in range(c-1))
        if count:
            ax(p,(-1)**(k-l+1)*count,geometric(bool_aug(l),k-l))
    for j in range(b):
        ax(p,(-1)**(b-j+1)*C(b,j),geometric(exc_aug(c,j),b-j))
    return tuple(p)

@cache
def B(r,k):
    return tuple((-1)**(r-k+1)*v for v in gamma(geometric(bool_aug(k),r-k-1)))

@cache
def corrections(r,c):
    out = []
    for b in range(r-c+1):
        k = c-1+b
        row = [(-1)**(r-k+1)*v for v in gamma(geometric(exc_aug(c,b),r-k-1))]
        ax(row,-c,B(r,k))
        if k+1 < r:
            ax(row,-1,B(r,k+1))
        out.append(tuple(row))
    return tuple(out)

def vertices(r,n):
    g = [0]*((r-1)//2+1)
    for k in range(r):
        ax(g,C(n,k),B(r,k))
    out = {0:tuple(g)}
    for c in range(2,r+1):
        W = C(n-c,r-1-c)+c*C(n-c,r-c)
        p = [W*a for a in g]
        for b,v in enumerate(corrections(r,c)):
            ax(p,C(n,r-1)*C(n-c,b),v)
        out[c] = tuple(p)
    return out

@cache
def newton(r):
    n0,D = r+2,2*(r-1)
    vs = [vertices(r,n) for n in range(n0,n0+D+1)]
    out = []
    for c in vs[0]:
        rows = [v[c] for v in vs]
        for j in range(D+1):
            if any(rows[0]):
                out.append((c,j,rows[0]))
            rows = [tuple(bi-ai for ai,bi in zip(a,b)) for a,b in zip(rows,rows[1:])]
    return out

def signed_eval(g,p,q,sgn):
    # q^deg(g) * sgn * g(p/q), with fixed ambient degree.
    z,h = 0,1
    for a in reversed(g):
        z,h = z*p+a*h,h*q
    return sgn*z

@cache
def boxes(g,precision):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    z = P.intervals(eps=sp.Rational(1,10**precision))
    assert len(z)==P.degree() and all(m==1 and b<0 for (a,b),m in z)
    return tuple(ab for ab,m in z)

def check(r,L):
    d = (r-1)//2
    assert len(L)==d
    tests = []
    for i,ab in enumerate(boxes(L,r+4),1):
        for u in set(ab):
            p,q = map(int,u.as_numer_denom())
            tests.append((p,q,(-1)**(d-i),i))
    nrows = 0
    for c,j,g in newton(r):
        nrows += 1
        if min(g[0],g[-1])<0 or (j==0 and min(g[0],g[-1])==0):
            return False,("endpoint",c,j)
        for p,q,sgn,i in tests:
            v = signed_eval(g,p,q,sgn)
            if v<0 or (v==0 and j==0):
                return False,("gap",i,"c",c,"Newton order",j)
    return True,nrows

for r in range(5,26):
    d = (r-1)//2
    candidates = [
        ("binEuler(%d)"%(2*d-1),gamma(bool_aug(2*d-1))),
        ("Euler(%d)"%(2*d),gamma(eul(2*d))),
        ("binEuler(%d)"%(2*d-2),gamma(bool_aug(2*d-2))),
        ("Euler(%d)"%(2*d-1),gamma(eul(2*d-1))),
    ]
    tested = [(name,*check(r,L)) for name,L in candidates]
    print("r",r,"interlacers certified for EVERY n >=",r+2,
          [name for name,ok,res in tested if ok],
          "nonzero Newton rows",len(newton(r)),
          "first obstruction for rejected choices",
          [(name,res) for name,ok,res in tested if not ok],flush=True)
```
