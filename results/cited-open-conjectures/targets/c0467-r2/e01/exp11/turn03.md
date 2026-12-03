```python
from functools import cache
from itertools import accumulate
from math import comb, gcd, lcm, prod
import sympy as S

T = [(6,), (3,3), (4,2), (5,1), (2,2,2), (3,2,1), (4,1,1),
     (2,2,1,1), (3,1,1,1), (2,1,1,1,1), (1,)*6]

@cache
def mark(mu, lam):
    if not mu:
        return int(not any(lam))
    return sum(mark(mu[1:], lam[:i]+(s-mu[0],)+lam[i+1:])
               for i,s in enumerate(lam) if s >= mu[0])

Y = S.Matrix([[mark(mu,lam) for lam in T] for mu in T])
I = Y.inv()

def trace(mu, x, d):
    r, h = len(mu), gcd(*mu)
    return (comb(2*r-2,r-1)-mu.count(1))*x**(r-1)*h*gcd(h,d)

# The denominator bound is on I times the volume vector, not on I itself.
for d in (1,2,3,6):
    B = S.Matrix([[trace(mu,1,d) if len(mu)-1 == k else 0
                   for k in range(6)] for mu in T])
    C = I*B
    D = lcm(*(int(v.q) for v in C))
    assert D == 360
    rows = [[int(D*C[i,k]) for k in range(6)] for i in range(11)]

    def scaled(x):
        return [sum(c*x**k for k,c in enumerate(row)) for row in rows]

    residues = [x for x in range(0,D,d*d)
                if all(v % D == 0 for v in scaled(x))]
    assert residues == list(range(0,D,6*d))

    Z = [scaled(6*d*(j+1)) for j in range(6)]
    assert all(v % D == 0 for z in Z for v in z)
    Z = [[v//D for v in z] for z in Z]
    print("d, integral residue count mod 360, initial orbit counts:",
          d,len(residues),Z[0])
    minima = []
    for k in range(6):
        assert min(Z[0]) >= 0
        minima.append(min(v for mu,v in zip(T,Z[0]) if len(mu)-1 >= k))
        Z = [[v-u for u,v in zip(z,w)] for z,w in zip(Z,Z[1:])]
    print("Newton differences: minima on rows of degree >= k:",minima)

# Independent check of the trace formula directly from the Ehrhart definition.
# A violated inequality can occur only at a singleton cycle, and at most one
# singleton can violate it. Its complement sums s,w obey b*s+a*w < a*b*k.
def ways(mu, bound):
    v = [1]+[0]*bound
    for ell in mu:
        for i in range(ell,bound+1):
            v[i] += v[i-ell]
    return v

t = S.symbols("t")
def poly(expr):
    return S.Poly(expr,t,domain=S.ZZ)

def numerator(mu,a,b):
    f,L,m = mu.count(1),lcm(*mu),2*len(mu)-1
    top = (m+1)*L-1
    cap = max(a,b)*top
    q = ways(mu,cap)
    N = [q[a*k]*q[b*k] for k in range(top+1)]
    if f:
        other = list(mu)
        other.remove(1)
        w = ways(other,cap)
        prefix = list(accumulate(w))
        for k in range(1,top+1):
            N[k] -= f*sum(w[s]*prefix[(a*b*k-1-b*s)//a] for s in range(a*k))
    H = [sum((-1)**j*comb(m,j)*N[k-j*L] for j in range(min(m,k//L)+1))
         for k in range(top+1)]
    assert not any(H[m*L:])
    num = S.Poly.from_list(H[:m*L][::-1],t,domain=S.ZZ)
    for ell in mu:
        num *= poly(1-t**ell)**2
    den = poly(1-t)*poly(1-t**L)**m
    common = num.gcd(den)
    num, den = num.exquo(common), den.exquo(common)
    assert den.eval(1) != 0
    assert num.eval(1) == den.eval(1)*trace(mu,a*b,gcd(6,a,b))
    return num,den

checked = 0
for a in range(1,7):
    for b in range(a,7):
        poles = []
        for mu in T:
            num,den = numerator(mu,a,b)
            checked += 1
            if den.degree() > 0:
                poles.append((mu,str(S.factor(den.monic().as_expr()))))
                if (a,b) == (1,1) and len(poles) == 1:
                    print("first explicit failed trace for (1,1):",
                          mu,S.cancel(num.as_expr()/den.as_expr()))
        assert a*b % 6 == 0 or poles
        print("weights",(a,b),"nonpolynomial traces:",poles)
print("exact at-one evaluations independently matched:",checked)
```
