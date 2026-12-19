```python
from collections import Counter
from math import isqrt
import sympy as S

t = S.symbols("t")
F = S.Rational
I = S.eye(11)

# Cell order: X0,X1,X2,X3, U ordinary,U endpoint, B1,B2,B3, Z endpoint,Z ordinary.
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
def char(q):
    return q.charpoly(t).as_poly().set_domain(S.QQ)

def variations(cs):
    signs = [S.sign(v) for v in cs if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def inertia(p,x):
    q = p.shift(x)
    a = variations(q.all_coeffs())
    b = variations([v*(-1)**k for (k,),v in q.terms()])
    return a,b,p.degree()-a-b

# One vertex per cell gives an induced transversal. Its three eigenvalues
# at -2 persist as three eigenvalues <= -2 by principal interlacing.
# Independently, the within-cell zero-sum subspaces give n-11 modes at -1.
for sw,c in enumerate(C):
    p = char(c-I)
    print("transversal orientation",sw,"charpoly",S.factor(p.as_expr()),
          "inertia at -2",inertia(p,-2))
    assert inertia(p,-2) == (8,0,3)
print("remaining square-sum lower bound: (n-11)+3*4 = n+1")
print("with 2*lambda2 <= n-2, excess over 2*lambda2+1 is at least 2")

def randic(q,n):
    d = list(map(int,q*S.ones(11,1)))
    terms = Counter()
    for i in range(11):
        for j in range(i,11):
            edges = int(n[i]*q[i,j]) // (2 if i==j else 1)
            if edges:
                terms[d[i]*d[j]] += edges
    scale = 10**55
    lo = hi = 0
    for v,e in terms.items():
        w = (scale*e)**2
        a = isqrt(w//v)
        lo += a
        hi += a + int(a*a*v != w)
    return sorted(terms.items()), (F(lo,scale),F(hi,scale))

def roots(p):
    return [ab for ab,m in p.intervals(eps=F(1,10**24)) for _ in range(m)]

def box(pair, digits=12):
    a,b = pair
    h = 10**digits
    return (int(S.floor(h*a)),int(S.ceiling(h*b)),h)

def inspect(left,z):
    n = left+[1,z-1]
    qs = [c*S.diag(*n)-I for c in C]
    p = char(qs[0])
    assert p == char(qs[1])
    lam = roots(p)[-2]
    assert lam[0] > -1
    a = [randic(q,n) for q in qs]
    o = int(a[1][1][1] < a[0][1][0])
    terms,r = a[o]
    other = a[1-o][1]
    drop = other[0]-r[1],other[1]-r[0]
    assert drop[0]>0 or terms==a[1-o][0]
    gap = r[0]-1-lam[1],r[1]-1-lam[0]
    return gap,drop,o,terms,r,lam,p

for pars in [(1,2,1,1,1),(1,20,1,1,1),(1,200,1,1,1),(1,2000,1,1,1),
             (1,2,1,1,100),(1,2,100,100,100),(10,2,2,5,50),(20,100,1,3,7)]:
    s,u,b1,b2,b3 = pars
    left = [s]*4+[u-1,1,b1,b2,b3]
    rho = roots(char(C[0][:9,:9]*S.diag(*left)-S.eye(9)))[-1]
    center = int(S.floor(rho[0]+1))
    zs = set(range(max(3,center-1),center+3))
    if s==b1==b2==b3==1:
        zs.add(sum(left))
    records = {z:inspect(left,z) for z in sorted(zs)}
    z = min(records,key=lambda j:records[j][0][1])
    gap,drop,o,terms,r,lam,p = records[z]
    print("params",pars,"z tested",sorted(zs),"best z",z,"lower orientation",o,
          "gap [a,b]/h",box(gap),"switch drop [a,b]/h",box(drop,18))
    if pars==(1,2,1,1,1):
        x = F(S.floor((lam[1]+r[0]-1)*5000),10000)
        assert lam[1]<x<r[0]-1
        print("  cell sizes",left+[1,z-1],"exact lower R = sum e/sqrt(d):",terms)
        print("  separator lambda2 < x < R-1:",x,"inertia",inertia(p,x))
    if s==b1==b2==b3==1:
        k = sum(left)
        print("  balanced k=z=u+7",k,"gap",box(records[k][0]))

# Balanced subsequence: each side has k vertices. The left side is missing
# six edges of K_k in either orientation; the bridge is the sole cross edge.
# Compress adjacency to the two normalized clique-side indicators.
k = S.symbols("k", positive=True)
H = S.Matrix([[k-1-12/k,1/k],[1/k,k-1]])
print("balanced compression eigenvalues",list(H.eigenvals()))
```
