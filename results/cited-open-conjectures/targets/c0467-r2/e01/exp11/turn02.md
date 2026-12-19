```python
from math import comb, gcd, prod
from functools import cache
from sympy import Matrix, Poly, cancel, factor, fraction, symbols

T = [(6,), (3,3), (4,2), (5,1), (2,2,2), (3,2,1), (4,1,1),
     (2,2,1,1), (3,1,1,1), (2,1,1,1,1), (1,)*6]

@cache
def mark(mu, lam):
    if not mu:
        return int(not any(lam))
    return sum(mark(mu[1:], lam[:i]+(s-mu[0],)+lam[i+1:])
               for i,s in enumerate(lam) if s >= mu[0])

Y = Matrix([[mark(mu,lam) for lam in T] for mu in T])
I = Y.inv()

def volume(mu, x, d):
    r, h = len(mu), gcd(*mu)
    return (comb(2*r-2,r-1)-mu.count(1))*x**(r-1)*h*gcd(h,d)

for d in (1,2,3,6):
    def coeff(x):
        return I*Matrix([volume(mu,x,d) for mu in T])
    Z = [coeff(6*d*(j+1)) for j in range(6)]
    print("d =",d,"initial orbit multiplicities:",list(Z[0]))
    mins = []
    for k in range(6):
        assert all(v.is_Integer and v >= 0 for v in Z[0])
        mins.append(min(Z[0][i] for i,mu in enumerate(T) if len(mu)-1 >= k))
        Z = [v-u for u,v in zip(Z,Z[1:])]
    print("Newton-column minima among rows of degree >= k:", mins)
    scaled = I*360
    assert all(v.is_Integer for v in scaled)
    residuals = [x for x in range(0,360,d*d)
                 if all(v.is_Integer for v in coeff(x))]
    assert residuals == list(range(0,360,6*d))
    print("integral realizable residues mod 360:", len(residuals),
          "spaced by",6*d)

# Independent exact reconstruction from fixed lattice points.
# Different singleton letters cannot both violate the crown inequality.
from math import lcm
t = symbols('t')

def restricted(mu, bound):
    v = [1]+[0]*bound
    for ell in mu:
        for i in range(ell,bound+1):
            v[i] += v[i-ell]
    return v

def numerator(mu,a,b):
    r, f, L = len(mu), mu.count(1), lcm(*mu)
    m = 2*r-1
    top = L*m-1
    q = restricted(mu,max(a,b)*top)
    N = [q[a*k]*q[b*k] for k in range(top+1)]
    if f:
        other = list(mu)
        other.remove(1)
        w = restricted(other,max(a,b)*top)
        from itertools import accumulate
        prefix = list(accumulate(w))
        for k in range(1,top+1):
            N[k] -= f*sum(w[s]*prefix[(a*b*k-1-b*s)//a] for s in range(a*k))
    H = Poly.from_list(list(reversed([
        sum((-1)**j*comb(m,j)*N[k-j*L] for j in range(k//L+1))
        for k in range(top+1)])), t).as_expr()
    return cancel(H*prod((1-t**ell)**2 for ell in mu)/((1-t)*(1-t**L)**m))

for a,b in [(1,1),(1,2),(1,3),(2,2),(3,3),(1,6),(2,3)]:
    poles = {}
    for mu in T:
        v = numerator(mu,a,b)
        assert v.subs(t,1) == volume(mu,a*b,gcd(6,a,b))
        den = factor(fraction(v)[1])
        if den.has(t):
            poles[mu] = str(den)
    print("weights",(a,b),"nonpolynomial traces and reduced denominators:",poles)
```
