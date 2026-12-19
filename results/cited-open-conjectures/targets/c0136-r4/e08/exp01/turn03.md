```python
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

# In the algebra delta^2=0, use keys (power of delta, genus, x-degree).
# The spatial basis is x^d/d!, so D_x simply lowers d by one.
# delta is the time of one distinguished high-descendent insertion.
def dx(a, k):
    return {(w,h,d-k): v for (w,h,d),v in a.items() if d >= k}

def mul(a, b):
    out = defaultdict(int)
    for (w,h,d),v in a.items():
        for (z,j,e),u in b.items():
            if w+z <= 1:
                out[w+z,h+j,d+e] += comb(d+e,d)*v*u
    return out

@cache
def splits(m, n):
    if n == 1:
        return [((m,), 1)]
    return [((i,)+js, comb(m,i)*c)
            for i in range(m+1) for js,c in splits(m-i,n-1)]

# U_z = D_x R_3 for z=t_2. Each row gives the explicit dispersion genus,
# coefficient, and differentiation orders of the factors in the monomial.
flow = [(0,Q(1,2),(0,0,1)), (1,Q(1,12),(0,3)),
        (1,Q(1,6),(1,2)), (2,Q(1,240),(5,))]

def two_punctures(g, q):
    D = 3*g-q
    # At z=delta=0, U=x; the tilted scalar kernel is
    # exp(t*x + eps^2*t^3/24). Thus D_x R_{D+1}=[t^D] of this kernel.
    init = {(0,0,1): Q(1)}
    for j in range(D//3+1):
        init[1,j,D-3*j] = Q(1,24**j*factorial(j))
    coeff = [init]  # coeff[m] = partial_z^m U at z=0, retaining delta
    for m in range(q):
        jets = {(i,k): dx(coeff[i], k) for i in range(m+1)
                for k in (0,1,2,3,5)}
        out = defaultdict(int)
        for H,c,orders in flow:
            for ms, multinomial in splits(m,len(orders)):
                a = jets[ms[0],orders[0]]
                for i,k in zip(ms[1:],orders[1:]):
                    a = mul(a,jets[i,k])
                for (w,h,d),v in a.items():
                    out[w,h+H,d] += c*multinomial*v
        assert all(d == m+2-3*h+w*(D-1) for w,h,d in out)
        coeff.append(out)
    return coeff[q].get((1,g,0), Q(0))

def recover(g, qmax):
    # J_q=<tau_2^q tau_(3g-2-q)>_g. Double string on the raised tail
    # has four cases: both hits on the tail, one on the tail, both on
    # one small mark, or hits on distinct small marks. Apply dilaton/string
    # to the resulting 1/0 marks; no division by a diagonal is needed.
    J = []
    for q in range(qmax+1):
        H = two_punctures(g,q)
        L = 2*g-2+q
        x = H
        if q >= 1:
            x -= q*(2*L+1)*J[q-1]
        if q >= 2:
            x -= q*(q-1)*(L-1)*(L+1)*J[q-2]
        J.append(x)
    assert J[0] == Q(1,24**g*factorial(g))
    return H,J

def vden(x,p):
    d,e = x.denominator,0
    while d % p == 0:
        d //= p
        e += 1
    return e

for g,q in [(2,2),(14,7),(15,7)]:
    H,J = recover(g,q)
    if g == 2:
        assert J[-1] == Q(7,240)
    if g == 14:
        assert J[-1] == Q(3899374900254139,1952377773931584552960000000)
    unit = 15**q*J[-1]
    residue = unit.numerator * pow(unit.denominator,-1,5) % 5
    print("g =",g,"q =",q,"tail =",3*g-2-q)
    print("  two-puncture value with raised tail:",H)
    print("  eligible integral:",J[-1])
    print("  denominator exponents at 5 for J_0,...,J_q:",[vden(x,5) for x in J])
    print("  15^q * J_q mod 5:",residue)
    if q == g//2:
        assert vden(J[-1],5) == q
        assert residue == pow(24**(g%2),-1,5)
```
