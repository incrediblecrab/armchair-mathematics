```python
from fractions import Fraction as F
from functools import cache
from math import isqrt
import sympy as sp

def limit(k,e,u,v,j,l):
    # Work in the exact quadratic field before taking the discriminant.
    K = sp.QQ.algebraic_field(sp.sqrt(k-1))
    one,zero = K.one,K.zero
    two = one+one
    q = one/K.from_sympy(sp.sqrt(k-1))
    x = q+one/q
    def response(a):
        z = zero
        for _ in range(a):
            z = one/(x-z)
        return z
    def wronskian(t):
        def L(i):
            return q**i+t*q**(-i)
        def R(i):
            return q**(e-i)+t*q**(i-e)
        a,b = L(u-1),L(u)
        for i in range(u,v+1):
            h = response(j) if i==u else response(l) if i==v else zero
            a,b = b,(x-h)*b-a
        return a*R(v+1)-b*R(v)
    # Sites m+u,m+v on d=2m+e. Write the hub solution as
    # q^i+f(q)q^-i, where f=(1-(k-1)q^2)/(q^2*(k-1-q^2)).
    # The quadratic variable is t=f/q^(2m). The same-order plain
    # comet has limiting t-values +/- q^(e+j+l).
    C,P,N = (wronskian(t) for t in (zero,one,-one))
    A,B = (P+N)/two-C,(P-N)/two
    assert A and wronskian(two)==(two*two)*A+two*B+C
    sq = K.to_sympy((B*B-two*two*A*C) /
                    (two*two*A*A*q**(2*(e+j+l))))
    assert sq.is_Rational and sq>0, sq
    return K.to_sympy(B/A),K.to_sympy(C/A),sq

def finite_gap(d,k,arms):
    prec = ((k-1)**(d-1)).bit_length()//2+80
    S = 1 << prec
    Q = S*S
    @cache
    def inertia(m):
        assert m*m>5*Q and m>0
        # The hub-deleted block is positive definite at m/S > sqrt(5).
        # Compute the determinant and one hub-deletion minor by expansion
        # at both arms. Positive leaf-denominator factors do not affect signs.
        p = [1,m]
        for _ in range(2,d+2):
            p.append(m*p[-1]-Q*p[-2])
        def segment(a,hubs):
            if hubs==0:
                return p[a]
            if hubs==1:
                return m*p[a]-k*Q*p[a-1]
            return m*m*p[a]-2*m*k*Q*p[a-1]+k*k*Q*Q*p[a-2]
        def det(end):
            active = [(u,j) for u,j in arms if u<=end]
            val = 0
            for mask in range(1<<len(active)):
                coef = 1
                cuts = [-1]
                for i,(u,j) in enumerate(active):
                    if mask & (1<<i):
                        cuts.append(u)
                        coef *= -Q*p[j-1]
                    else:
                        coef *= p[j]
                cuts.append(end+1)
                for a,b in zip(cuts,cuts[1:]):
                    coef *= segment(b-a-1,int(a==-1)+int(b==d+1))
                val += coef
            return val
        D = det(d)
        if D<0:
            return 1
        assert D
        minor = det(d-1)
        assert minor
        return 0 if minor>0 else 2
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
    B,C,sq = limit(k,e,u,v,j,l)
    print(name,"limiting monic quadratic: B,C =",B,C,
          "; exact squared same-k ratio =",sq,flush=True)
    for n in (36,44,52,68,100,148,198):
        d = n-2*k-j-l-1
        m = d//2
        assert d==2*m+e
        A = finite_gap(d,k,((m+u,j),(m+v,l)))
        J = finite_gap(d+j+l,k,())
        lo,hi = A[0]/J[1],A[1]/J[0]
        print("n",n,"same-k ratio times 10^9 enclosed by",
              (lo*10**9).__floor__(),(hi*10**9).__ceil__(),flush=True)
```
