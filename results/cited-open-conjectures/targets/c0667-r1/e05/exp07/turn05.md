```python
import sympy as sp
from math import isqrt
from fractions import Fraction as F
from functools import cache

# Separate the effect of the two defects from the cost of using a
# nonoptimal k: compare with the SAME-k comet at the SAME order.
q, t = sp.symbols("q t", positive=True)
x = q + 1/q

def limiting_ratio(e, u, v, j, l, k):
    # d=2m+e, actual sites m+u,m+v. The solution propagated
    # from a hub is proportional to q^i+f(q)q^(-i), where
    # f(q)=(1-(k-1)q^2)/(q^2*(k-1-q^2)). Write f=q^(2m)t.
    def left(i):
        return q**i + t*q**(-i)
    def right(i):
        return q**(e-i) + t*q**(i-e)
    def response(j):
        a,b = 0,1
        for _ in range(j):
            a,b = b,sp.cancel(x*b-a)
        return a/b
    a,b = left(u-1),left(u)
    for i in range(u,v+1):
        h = response(j) if i==u else response(l) if i==v else 0
        a,b = b,sp.cancel((x-h)*b-a)
    D = sp.Poly(sp.cancel(a*right(v+1)-b*right(v)), t)
    # At the simple zero q0 of f, the two distinct limiting t's
    # give root displacements q0^(2m)*t/f'(q0) to leading order.
    # The undecorated comparator has t=+/-q^(e+j+l).
    sq = sp.factor(sp.discriminant(D.as_expr(),t) /
                   (4*D.LC()**2*q**(2*(e+j+l))))
    q0 = 1/sp.sqrt(k-1)
    assert sp.simplify(D.LC().subs(q,q0)) != 0
    sq0 = sp.factor(sq.subs(q,q0))
    assert sq0.is_Rational and sq0>0
    return sq0,sp.sqrt(sq0).simplify()

# Independent finite check via the four-term deletion formula. For x>sqrt(5)
# the hub-deleted interior is positive definite, so there are at most two
# eigenvalues above x. A negative determinant puts x between the roots.
def finite_gap(d,k,arms):
    prec = ((k-1)**(d-1)).bit_length()//2 + 80
    S = 1 << prec
    Q = S*S
    @cache
    def inertia(m):
        assert m*m>5*Q
        # All minors below are determinants of S(xI-A) after eliminating
        # hub leaves, with positive factors m for each retained hub.
        p = [1,m]
        for i in range(2,d+2):
            p.append(m*p[-1]-Q*p[-2])
        def path(a):
            return 0 if a<0 else p[a]
        def seg(a,hubs):
            if hubs==0:
                return path(a)
            if hubs==1:
                return m*path(a)-k*Q*path(a-1)
            return m*m*path(a)-2*m*k*Q*path(a-1)+k*k*Q*Q*path(a-2)
        def B(deleted, end):
            cuts = [-1]+list(deleted)+[end+1]
            ret = 1
            for a,b in zip(cuts,cuts[1:]):
                ret *= seg(b-a-1,int(a==-1)+int(b==d+1))
            return ret
        def det(end):
            active = [(u,j) for u,j in arms if u<=end]
            val = 0
            for mask in range(1<<len(active)):
                coef = 1
                cuts = []
                for i,(u,j) in enumerate(active):
                    if mask>>i&1:
                        cuts.append(u)
                        coef *= -Q*path(j-1)
                    else:
                        coef *= path(j)
                val += coef*B(cuts,end)
            return val
        D = det(d)
        if D<0:
            return 1
        if D==0:
            raise ArithmeticError("dyadic eigenvalue")
        # For a positive two-by-two Schur determinant, a principal
        # diagonal minor distinguishes zero from two negative directions.
        return 0 if det(d-1)>0 else 2
    center = isqrt(k*k*Q//(k-1))
    w = isqrt(Q//((k-1)**(d-1)))+2
    while inertia(center-w)<2 or inertia(center+w)!=0:
        w *= 2
    def root(rank):
        lo,hi = center-w,center+w
        while hi-lo>1:
            mid = (lo+hi)//2
            if inertia(mid)>=rank:
                lo = mid
            else:
                hi = mid
        return lo
    delta = root(1)-root(2)
    return F(delta-1,S),F(delta+1,S)

for name,k,e,u,v,j,l in [("length stagger",7,0,-1,1,1,2),
                           ("site stagger",6,1,-2,2,1,1)]:
    sq,rad = limiting_ratio(e,u,v,j,l,k)
    print(name,"exact limiting squared ratio",sq,"ratio",rad,flush=True)
    for n in (36,44,52,68,100,148,198):
        d = n-2*k-j-l-1
        m = d//2
        assert d==2*m+e
        A = finite_gap(d,k,((m+u,j),(m+v,l)))
        B = finite_gap(d+j+l,k,())
        lo,hi = A[0]/B[1],A[1]/B[0]
        print("n",n,"same-k ratio times 10^9 enclosed by",
              (lo*10**9).__floor__(),(hi*10**9).__ceil__(),flush=True)
```
