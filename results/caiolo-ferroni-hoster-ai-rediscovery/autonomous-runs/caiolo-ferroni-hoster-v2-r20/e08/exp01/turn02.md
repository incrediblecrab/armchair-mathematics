```python
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

q = sp.symbols("q")

@cache
def gauss(n,k):
    if not 0 <= k <= n:
        return sp.S.Zero
    if k == 0:
        return sp.S.One
    return sp.expand(gauss(n-1,k-1) + q**k*gauss(n-1,k))

@cache
def mu_abs(d,b,a):
    # All points outside D (dimension d), and a independent axes in D.
    # A characteristic-polynomial field-method count groups maps by kernel J.
    # Allowed J are subspaces of D containing none of the retained axes.
    n = d+b
    ans = 0
    for j in range(d+1):
        choices = sum((-1)**h*comb(a,h)*gauss(d-h,j-h) for h in range(a+1))
        ans += (-1)**j*choices*q**comb(n-j,2)
    return sp.expand(ans)

def point_sum(d,b,a):
    if b == 0:
        assert d == a
        return d
    return sp.expand(q**d * gauss(b,1) * q**comb(d+b-1,2)
                     + (a*mu_abs(d-1,b,a-1) if a else 0))

def triangle_family():
    # Type (d,b,a): dim(U intersect P), dim(projection away from P),
    # and number of triangle points in U. Every U not in P is spanned.
    A = mu_abs(3,2,3)
    W = [sp.S.Zero]*4
    J = sp.S.Zero
    for k in (1,2,3):
        for d in range(4):
            b = k-d
            if not 0 <= b <= 2:
                continue
            for a in range(d+1):
                if not b and a != d:
                    continue
                choices_D = comb(3,a)*sum((-1)**h*comb(3-a,h)*gauss(3-a-h,d-a-h)
                                           for h in range(4-a))
                count = choices_D * gauss(2,b) * q**((3-d)*b)
                above = q**comb(5-k,2) if b else mu_abs(3-d,2,3-d)
                W[k] += count*mu_abs(d,b,a)*above
                if k == 3:
                    J += count*point_sum(d,b,a)*above
    assert sp.expand(W[1]-point_sum(3,2,3)) == 0
    return [sp.expand(v) for v in (A,W[1],W[2],W[3],J)]

A,U,V,T,J = triangle_family()
assert [v.subs(q,2) for v in (A,U,V,T,J)] == [776,1704,2008,1934,3738]
B,C = sp.expand(U+V+T-3*A),sp.expand(J-U-T+A)
gap,disc = sp.expand(U*T-A*J),sp.expand(B**2-4*A*C)
print("Triangle-plane family (A,W1,W2,W3,W13), factored:")
for v in (A,U,V,T,J):
    print(sp.factor(v))
for name,v in (("gap",gap),("discriminant",disc),("3A-W1",3*A-U)):
    shifted = sp.Poly(v.subs(q,q+2),q)
    print(name,sp.factor(v))
    print("ascending coefficients after q=2+t:",list(reversed(shifted.all_coeffs())))
print("q, global point ratio, weighted plane point ratio, quotient, discriminant")
for p in (2,3,4,5,7,9,16,101):
    aa,uu,tt,jj,dd = [int(f.subs(q,p)) for f in (A,U,T,J,disc)]
    print(p,Fraction(uu,aa),Fraction(jj,tt),Fraction(uu*tt,aa*jj),dd)
s = sp.symbols("s")
print("quotient at infinity:",
      sp.series(sp.cancel(U*T/(A*J)).subs(q,1/s),s,0,6))
```

