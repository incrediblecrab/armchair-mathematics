```python
from math import comb, factorial, prod
import sympy as sp

z, y = sp.symbols("z y")

def C(q, j):
    return sp.Rational(1, factorial(j)) * prod(q-i for i in range(j))

def uniform_gamma(r):
    # Recover the three gamma coefficients from [x^0,x^1,x^2] of Prop. 6.9.
    A = [1]
    H = [C(z-1, r-1), 0, 0]
    for j in range(r-1):
        w = C(z, j)*C(z-j-1, r-j-1)
        for k, v in enumerate(A):
            for d in range(1, min(r-j-1, 2-k)+1):
                H[k+d] += w*v
        A = [((k+1)*A[k] if k < len(A) else 0)
             + ((j+1-k)*A[k-1] if k else 0) for k in range(j+1)]
    a = H[0]
    b = H[1] - (r-1)*a
    c = H[2] - comb(r-1, 2)*a - (r-3)*b
    return [sp.expand(v) for v in (a,b,c)]

for r in (5,6):
    U = uniform_gamma(r)
    Ur = tuple(int(v.subs(z,r)) for v in U)
    assert Ur == {5:(1,22,16), 6:(1,52,136)}[r]

    # Merging the ordinary hyperplanes inside an s-block subtracts U_s:
    # the flag-count change is local, and doing this on s points alone
    # gives a top augmentation, whose dual Chow polynomial is zero.
    # Therefore g = U_n - U_h - m U_r. If L is the ordinary-block count,
    # r*g = L*U_r + sum_{k=h}^{n-1} V(k).
    V = [sp.expand(r*(v.subs(z,z+1)-v) - C(z,r-2)*u)
         for v,u in zip(U,Ur)]
    W = sp.expand(-16*V[0] + 4*V[1] - V[2])
    print("rank",r,"gamma U_r",Ur)
    print("W(k) = -16 V(k,-1/4):",sp.factor(W))
    print("W(r+1+y):",sp.factor_terms(sp.expand(W.subs(z,r+1+y))))
    print("all shifted W coefficients positive:",
          all(v>0 for v in sp.Poly(W.subs(z,r+1+y),y).all_coeffs()))

    # Refine the bounded sweep using a necessary (not sufficient) condition:
    # m cannot exceed the number of eligible r-sets. If the resulting global
    # minimum is at m=0, it is the exact minimum over actual matroids.
    vals = {k:tuple(int(v.subs(z,k)) for v in U) for k in range(r,61)}
    best = None
    def D(g):
        a,b,c = g
        return b*b-4*a*c
    for n in range(r+2,61):
        for h in range(r+1,n):
            free = comb(n,r-1)-comb(h,r-1)
            eligible = comb(n,r)-comb(h,r)-(n-h)*comb(h,r-1)
            K = min(free//r, eligible)
            def g(m):
                return tuple(a-b-m*s for a,b,s in zip(vals[n],vals[h],Ur))
            p = D(Ur)
            q = D(g(1))-D(g(0))-p
            choices = {0,K}
            if p>0:
                v = -q//(2*p)
                choices.update(i for i in (v,v+1) if 0<=i<=K)
            row = min((D(g(i)),n,h,i,g(i)) for i in choices)
            best = row if best is None else min(best,row)
    print("eligibility-refined minimum (D,n,h,m,g):",best)
```
