```python
from collections import Counter
from math import isqrt
import sympy as S

t = S.symbols("t")
F = S.Rational

# Order: X0,X1,X2,X3, U ordinary,U endpoint, B1,B2,B3, Z endpoint,Z ordinary.
def pattern(sw):
    c = S.zeros(11)
    for group in (range(4), range(4,9), range(9,11)):
        for i in group:
            for j in group:
                c[i,j] = 1
    for i in range(4):
        for j in range(4,9):
            c[i,j] = c[j,i] = int(j < 6 or ((i in (0,j-5)) != sw))
    c[5,9] = c[9,5] = 1
    return c

C = [pattern(False), pattern(True)]
def char(c,n):
    return (c*S.diag(*n)-S.eye(len(n))).charpoly(t).as_poly().set_domain(S.QQ)

def variations(cs):
    signs = [int(S.sign(a)) for a in cs if a != 0]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def inertia(p,x):
    q = p.shift(x)
    a = variations(q.all_coeffs())
    b = variations([v*(-1)**k for (k,),v in q.terms()])
    return a,b,p.degree()-a-b

def roots(p):
    return [ab for ab,m in p.intervals(eps=F(1,10**24)) for _ in range(m)]

def randic(c,n):
    q = c*S.diag(*n)-S.eye(11)
    d = list(map(int,q*S.ones(11,1)))
    terms = Counter()
    for i in range(11):
        for j in range(i,11):
            edges = int(n[i]*q[i,j]) // (2 if i==j else 1)
            if edges:
                terms[d[i]*d[j]] += edges
    h = 10**55
    lo = hi = 0
    for v,e in terms.items():
        w = (h*e)**2
        a = isqrt(w//v)
        lo += a
        hi += a + (a*a*v != w)
    return sorted(terms.items()),(F(lo,h),F(hi,h))

def box(pair,digits=12):
    a,b = pair
    h = 10**digits
    return int(S.floor(a*h)),int(S.ceiling(b*h)),h

for c in C:
    p = char(c,[1]*11)
    assert inertia(p,-2) == (8,0,3)
    print("transversal charpoly:", S.factor(p.as_expr()))

def inspect(left,z):
    n = left+[1,z-1]
    p = char(C[0],n)
    assert p == char(C[1],n)
    lam = roots(p)[-2]
    assert lam[0] > -1
    vals = [randic(c,n) for c in C]
    o = 1 if vals[1][1][1] < vals[0][1][0] else 0
    terms,r = vals[o]
    other = vals[1-o][1]
    drop = other[0]-r[1],other[1]-r[0]
    assert drop[0]>0 or terms==vals[1-o][0]
    gap = r[0]-1-lam[1],r[1]-1-lam[0]
    return gap,drop,o,terms,r,lam,p

for pars in [(1,2,1,1,1),(1,20,1,1,1),(1,200,1,1,1),(1,2000,1,1,1),
             (1,2,1,1,100),(1,2,100,100,100),(10,2,2,5,50),(20,100,1,3,7)]:
    s,u,b1,b2,b3 = pars
    left = [s]*4+[u-1,1,b1,b2,b3]
    rho = roots(char(C[0][:9,:9],left))[-1]
    center = int(S.floor(rho[0]+1))
    zs = set(range(max(3,center-1),center+3))
    balanced = s==b1==b2==b3==1
    if balanced:
        zs.add(sum(left))
    records = {z:inspect(left,z) for z in sorted(zs)}
    z = min(records,key=lambda j:records[j][0][1])
    gap,drop,o,terms,r,lam,p = records[z]
    assert gap[0]>0
    print("params",pars,"z tested",sorted(zs),"best z",z,"lower orientation",o,
          "gap [a,b]/h",box(gap),"switch drop [a,b]/h",box(drop,18))
    if pars==(1,2,1,1,1):
        x = F(S.floor((lam[1]+r[0]-1)*5000),10000)
        assert lam[1]<x<r[0]-1
        print("  cell sizes",left+[1,z-1],"exact lower R = sum e/sqrt(d), (d,e):",terms)
        print("  lambda2 < x < R-1:",x,"inertia",inertia(p,x))
    if balanced:
        k = sum(left)
        print("  balanced k=z=u+7",k,"gap",box(records[k][0]))

# Balanced subsequence: left is K_k minus six edges, right is K_k.
# The compression to normalized side indicators gives a lower bound on lambda2.
k = S.symbols("k",positive=True)
H = S.Matrix([[k-1-12/k,1/k],[1/k,k-1]])
print("balanced compression eigenvalues:",list(H.eigenvals()))
```
