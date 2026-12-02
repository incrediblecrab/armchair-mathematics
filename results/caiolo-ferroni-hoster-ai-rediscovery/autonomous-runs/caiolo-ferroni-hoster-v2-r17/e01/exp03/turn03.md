```python
from functools import cache
from math import comb
import sympy as sp

q = sp.Symbol("q")
Z = sp.Poly(0, q, domain=sp.ZZ)
U = Z + 1
X = Z + q

@cache
def G(k,j):
    if not 0 <= j <= k:
        return Z
    if j in (0,k):
        return U
    return G(k-1,j-1) + X**j * G(k-1,j)

def pencils(R):
    # Gamma basis of 1+x+...+x^d; its symmetry degree is d.
    I = [[(-1)**i * comb(d-i,i) for i in range(d//2+1)] for d in range(R+1)]
    F = {("P",0):[U]}
    out = {}
    for k in range(1,R+1):
        for t in (("P","B","E") if k>=2 else ("P","B")):
            f = [Z]*(k//2+1)
            h = [Z]*((k-1)//2+1)
            for j in range(k):
                if t=="P":
                    counts = [("P",G(k,j))]
                elif t=="B":
                    counts = [("P",G(k-1,j)),("B",G(k-1,j-1))]
                else:
                    e = G(k-2,j-2)
                    counts = [("P",G(k,j)-e),("E",e),
                              ("B",X**(2*j-2)*G(k-2,j-1) if j else Z)]
                v = [Z]*(j//2+1)
                for typ,c in counts:
                    if not c.is_zero:
                        for i,a in enumerate(F[typ,j]):
                            v[i] += c*a
                d = k-j
                for i,a in enumerate(v):
                    a *= (-1)**(d+1)
                    for l,b in enumerate(I[d]):
                        f[i+l] += a*b
                    for l,b in enumerate(I[d-1]):
                        h[i+l] += a*b
            F[t,k] = f
            if t=="P":
                p = h
            elif t=="E":
                out[k] = (p,[a-b for a,b in zip(h,p)])
    return out

def bezout_minors(p,s):
    # Coefficient matrix of (s(u)p(v)-p(u)s(v))/(u-v).
    m = len(p)-1
    B = [[Z for j in range(m)] for i in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            c = s[i]*p[j]-p[i]*s[j]
            for l in range(i-j):
                B[i-1-l][j+l] += c
    @cache
    def det(cols):
        if not cols:
            return U
        k = len(cols)-1
        return sum(((-1)**(k+j) * B[k][c] * det(cols[:j]+cols[j+1:])
                    for j,c in enumerate(cols)), Z)
    return [det(tuple(range(k))) for k in range(1,m+1)]

V = pencils(12)
assert [[int(f.eval(2)) for f in row] for row in V[5]] == [[1024,3872,900],[512,3136,888]]
for r in range(5,13):
    p,s = V[r]
    D = bezout_minors(p,s)
    # Positivity of every leading principal minor at every q>=2 implies
    # positive definiteness. A nonreal root z of p+n*s would make the
    # Bezout form vanish on (1,z,...,z^(m-1)) paired with its conjugate.
    def cert(d):
        if d.is_zero:
            return ("zero",)
        v = min(k for (k,),c in d.terms())
        a = d.exquo(X**v).shift(2)
        return (int(v), int(a.degree()), bool(min(a.all_coeffs())>0))
    print("r",r,"minor certificates (q-valuation, shifted degree, all coefficients >0):",
          [cert(d) for d in D],flush=True)
    if r==7:
        print("r=7,q=2 gamma base and increment:",
              [[int(f.eval(2)) for f in row] for row in (p,s)])
```

