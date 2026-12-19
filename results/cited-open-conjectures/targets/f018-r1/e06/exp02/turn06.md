```python
from math import comb, factorial
from fractions import Fraction as Q
import sympy as sp

x = sp.Symbol("x")

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def fall(n,k):
    return C(n,k)*factorial(k)

def kernel(N,d):
    L, k = 4*N-d, 2*N
    # R(y) = (1+y)^k y^(k-L) (d/dy)^k [y^L (1+y)^k] / k!
    R = sp.Poly(sp.cancel((1+x)**k*x**(k-L) *
                 sp.diff(x**L*(1+x)**k,x,k)/factorial(k)),x)
    w = [C(k,m)*int(R.nth(d-m)) for m in range(min(k,d)+1)]
    W = sp.Poly.from_list(w[::-1],x)
    phi = (sp.Poly(x**L,x)*W).diff((x,L))
    B = [int(phi.nth(m)) for m in range(len(w))]
    assert B == [v*factorial(L+m)//factorial(m) for m,v in enumerate(w)]
    return w,B

def exact(N,d,H,w):
    gamma = [sum(v*C(m+t,m)*C(4*N-d+m,H-t) for m,v in enumerate(w))
             for t in range(H+1)]
    bi = [C(3*N,i)*sum(C(2*N,t-i)*gamma[t] for t in range(i,H+1))
          for i in range(H+1)]
    return [sum(b*C(H-i,q) for i,b in enumerate(bi)) for q in range(H+1)]

def certificate(N,d,H,B,s):
    # Finite, negative-real-rooted Laguerre inputs, or their exact
    # coefficientwise limit s=None. Only degrees through H+deg(phi) matter.
    c = 4*N-d-H
    e, off = abs(c),max(-c,0)
    top = H+len(B)-1
    p = []
    for r in range(top+1):
        j = r-off
        p.append(0 if j<0 else Q(1,factorial(j)*factorial(e+j))
                 if s is None else Q(C(s,j),s**j*factorial(e+j)))
    f = [Q(0)]*(H+1)
    for bm in B:
        for t in range(H+1):
            f[t] += bm*p[t]
        p = [(t+1)**2*p[t+1] for t in range(len(p)-1)]  # Lambda = D x D
    # Jensen multiplier (H)_t/H!, then (1+D)^(2N), then multiplier (3N)_i.
    g = [y/factorial(H-t) for t,y in enumerate(f)]
    bi = [fall(3*N,i)*sum(C(2*N,t-i)*fall(t,t-i)*g[t]
                            for t in range(i,H+1)) for i in range(H+1)]
    return [sum(b*C(H-i,q) for i,b in enumerate(bi)) for q in range(H+1)]

def negative_roots(a, upper):
    p = sp.Poly.from_list(list(reversed(a)),x)
    if p.is_zero:
        return
    iv = p.intervals(eps=sp.Rational(1,1000))
    assert sum(m for _,m in iv) == p.degree()
    # Shift to check the endpoint exactly, without relying on isolation width.
    assert all(v >= 0 for v in p.shift(upper).all_coeffs())

for N,d,H in [(2,1,3),(2,3,5),(2,3,9),(3,7,11),(3,9,16),(2,0,18)]:
    w,B = kernel(N,d)
    negative_roots(B,0)
    a = exact(N,d,H,w)
    assert a == certificate(N,d,H,B,None) and a[0]
    negative_roots(a,-1)
    # Each tested coefficient is polynomial in 1/s of degree at most T.
    # Recover its exact constant term from finite real-rooted polynomials.
    T = H+len(B)-1-max(H+d-4*N,0)
    ss = list(range(T+1,2*T+2))
    recovered = [Q(0)]*(H+1)
    for j,s in enumerate(ss):
        finite = certificate(N,d,H,B,s)
        negative_roots(finite,-1)
        weight = Q((-1)**(T-j)*s**T,factorial(j)*factorial(T-j))
        recovered = [u+weight*v for u,v in zip(recovered,finite)]
    assert recovered == a
    print("N,d,H; sign of 4N-d-H; degree; exact finite approximants:",
          (N,d,H),sp.sign(4*N-d-H),max(q for q,v in enumerate(a) if v),len(ss))
print("All three signs covered; exact Jensen-limit construction reproduces every coefficient.")
```
