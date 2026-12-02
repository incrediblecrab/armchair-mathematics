```python
from math import comb
import sympy as S

k = 8
x = S.symbols("x")
X = S.Poly(x, x, domain=S.ZZ)
one = X**0
A = [one]
for j in range(1, k + 1):
    f = A[-1]
    A.append((one + (j-1)*X)*f + X*(one-X)*f.diff())
B = [sum((comb(j,i)*X**(j-i)*A[i] for i in range(j+1)), 0*X)
     for j in range(k+1)]
D = [sum(((-1)**(j-i)*comb(j,i)*A[i] for i in range(j+1)), 0*X)
     for j in range(k+1)]
basis = [B[j]*D[k-j] for j in range(k+1)]
correction = (one+X)*A[k]

def gamma(f):
    g = []
    for i in range(k//2+1):
        v = int(f.nth(i))
        g.append(v)
        f -= v*X**i*(one+X)**(k-2*i)
    assert f.is_zero
    return g

G = [gamma(p) for p in basis]
C = gamma(correction)

def formula(a,b,n):
    c = [0]*(k+1)
    for i in range(a+1):
        for j in range(b+1):
            c[i+j] += comb(a,i)*2**i*comb(b,j)*n**j
    return [sum(c[j]*G[j][i] for j in range(k+1))-C[i]
            for i in range(k//2+1)]

def incidence(a,b,n):
    # 0: at most one column per occupied leg; 1: whole occupied legs.
    # There is no type (1,0,0) after deleting the tip.
    types = sorted((p+q+h,h,p,q) for p in range(a+1) for q in range(b+1)
                   for h in (0,1) if not h or p+q)
    def zeta(u,v):
        _,h,p,q = u
        _,l,s,t = v
        if h>l or p>s or q>t:
            return 0
        z = comb(a-p,s-p)*comb(b-q,t-q)
        return z if l else z*2**(s-p)*n**(t-q)
    # From the definitions H*=W^{-1}V, where V=(zeta^rev)^sgn
    # and W=(zeta^sgn-xV)/(1-x). Compute the bottom row by flat type.
    row = []
    for j,v in enumerate(types):
        r = v[0]
        f = [int(j==0)] + [0]*r
        for u,prev in zip(types[:j],row):
            z = zeta(u,v)
            if z:
                d = r-u[0]
                w = -(-1)**d*z
                for i,coef in enumerate(prev):
                    for e in range(d+1):
                        f[i+e] += w*coef
        row.append(f)
    h = [0]*(k+2)
    for u,f in zip(types,row):
        d = k+1-u[0]
        w = (-1)**d*zeta(u,types[-1])
        for i,v in enumerate(f):
            h[d+i] += w*v
    return gamma(S.Poly.from_list(h[::-1],x,domain=S.ZZ))

def hermite(g):
    d = len(g)-1
    # Monic polynomial of roots g[d]*alpha, for G(alpha)=0.
    c = [1]+[g[d-i]*g[d]**(i-1) for i in range(1,d+1)]
    p = [d]
    for m in range(1,2*d-1):
        v = sum(c[i]*p[m-i] for i in range(1,min(d,m-1)+1))
        p.append(-v-(m*c[m] if m<=d else 0))
    return [int(S.Matrix(j,j,lambda r,s:p[r+s]).det(method="bareiss"))
            for j in range(1,d+1)]

def shift_coeffs(values):
    # Exact coefficients in y=n-3, via Newton forward interpolation.
    v = list(values)
    newton = []
    fac = 1
    while v:
        q,r = divmod(v[0],fac)
        assert not r
        newton.append(q)
        fac *= len(newton)
        v = [b-a for a,b in zip(v,v[1:])]
    p = []
    for i in reversed(range(len(newton))):
        q = [newton[i]]+[0]*len(p)
        for j,t in enumerate(p):
            q[j] -= i*t
            q[j+1] += t
        p = q
    return p

for b in range(1,k):
    a = k-b
    d = k//2
    for n in range(3,4+b):
        assert incidence(a,b,n)==formula(a,b,n)
    # Both constructions have degree <= b in n: singleton choices in a
    # chain can charge each of the b large legs at most once.
    test_n = [3,4,5,8,16,64,256,10**6]
    counts = []
    for n in test_n:
        g = formula(a,b,n)
        p = S.Poly.from_list(g[::-1],x).sqf_part()
        counts.append((p.degree(),int(p.count_roots(-S.oo,0))))
    # The j-th scaled Hermite determinant has degree <= b*j*(j-1).
    bound = b*d*(d-1)
    rows = []
    for n in range(3,4+bound):
        g = formula(a,b,n)
        rows.append(g+hermite(g))
    polynomials = []
    for i in range(d+1):
        polynomials.append(shift_coeffs([r[i] for r in rows[:b+1]]))
    for j in range(1,d+1):
        m = b*j*(j-1)
        polynomials.append(shift_coeffs([r[d+j] for r in rows[:m+1]]))
    print("a,b", (a,b), "Sturm(degree,negative)", sorted(set(counts)),
          "gamma/Hermite negative-coefficient counts at n=3+y",
          [sum(v<0 for v in p) for p in polynomials],
          "positive constants", all(p[0]>0 for p in polynomials),
          flush=True)
    if b==1:
        print("gamma ascending in t, each ascending in y:",polynomials[:d+1])
        print("Hermite leading minors at n=3:",[p[0] for p in polynomials[d+1:]])
```
