```python
import sympy as s
from functools import cache

q, m, x, v, a, b, e = s.symbols("q m x v a b e")
W, L, N = s.symbols("W L N")  # L = lines minus one, N = points minus one
A = q**7*W
B = (q*(q**5+2*q**4+2*q**3+2*q**2+1)*W
     + q**3*(q**4+q**2+q+1)*L + q**5*(q**2+q+1)*N)
C = q*(q+1)*W + q*(q+1)*(q**4+1)*L + q**3*(q+1)*N + q**5*(q+1)

# Strengthen the separator: test A + B*t + 2*C*t**2, not just G(t).
z = -q**2/(2*(q+1))
test = A + z*B + 2*z**2*C
normalized = s.factor((2*(1+1/q)*test/A).subs(
    {L:a*W/q, N:b*W/q}).subs(W,q/e).subs(q,1/v))
slack = s.symbols("slack")  # b = 1 + e + slack, since W <= q*(N-1)
cert = s.Poly(s.cancel(-normalized.subs(b,1+e+slack)), v,a,e,slack)
print("Strong separator normalized:", s.collect(normalized.expand(), (a,b,e)))
print("Negative of test after slack:", cert.as_expr())
assert all(c > 0 for c in cert.coeffs()) and cert.coeff_monomial(v) > 0

# Independent CH=A computation for the pencil, with no ascent or flag counts.
# V=F_q^3 + F_q^2; retain the vertex and points projecting to m directions.
# A flat type (h,i) records vertex intersection and projection dimensions.
@cache
def gaussian(n,k):
    if k==0 or k==n:
        return 1
    return s.expand(gaussian(n-1,k-1)+q**k*gaussian(n-1,k))

@cache
def chow(h,i):
    val = (-x)**(5-h-i)
    for H in range(h,4):
        for I in range(i,3):
            d = H+I-h-i
            if d==0:
                continue
            count = gaussian(3-h,H-h)*q**((3-H)*(I-i))
            if (i,I)==(0,1):
                count *= m
            val -= count*(-1)**d*sum(x**k for k in range(d+1))*chow(H,I)
    return s.expand(val)

sub = {W:q**2*(m-1), L:q**2+m-1, N:m*q}
ap,bp,cp = [s.factor(z0.subs(sub)) for z0 in (A,B,C)]
assert s.expand(chow(0,0)-ap*(1+x)**4-bp*x*(1+x)**2-cp*x**2)==0
print("Direct flat recurrence agrees identically for all spanning pencils.")
print("Half-pencil q=4: H* =", chow(0,0).subs({q:4,m:2}))
print("q=4 strong separator: t, value =", z.subs(q,4), test.subs(sub).subs({q:4,m:2}))
p = s.symbols("p", positive=True)
abc = [s.Poly(z0.subs(m,p*q),q) for z0 in (ap,bp,cp)]
print("m/q -> p: degrees and leading coefficients:", [(f.degree(),f.LC()) for f in abc])
print("Limiting R minus 2:", s.factor(abc[1].LC()**2/(4*abc[0].LC()*abc[2].LC())-2))
```
