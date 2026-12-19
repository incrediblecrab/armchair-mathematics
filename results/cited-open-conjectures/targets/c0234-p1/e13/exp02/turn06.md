```python
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from sympy import Poly, QQ, Rational as Q, symbols

y = symbols("y")
def poly(x):
    return Poly(x, y, domain=QQ)

Y, one, zero = poly(y), poly(1), poly(0)
M, K = (Y-1)**8, (Y-3)**3
I = M.invert(K)
A = (one-Y)**8 * (one-Q(1,3)*Y)**3
seed = (1,1,2,6,6,5,4,1,5,5,5,5,2,2,4,4,2,2,3,6,6,1,4)

def jet(t, v, m, b, h):
    T, e = Y+t, poly(v)
    slope = t*(b*t**11-2*h*v)
    for j in range(1,m):
        r = one+T*e*(b*T**11-h*e)
        e -= r.nth(j)/slope * Y**j
    assert (one+T*e*(b*T**11-h*e)).rem(Y**m).is_zero
    return e.compose(Y-t)

def word(u,v):
    u,v = Q(u),Q(v)
    h = (3**11/u-1/(3*v))/(3**11*u-v)
    b = h*u-1/u
    r,s = jet(1,u,8,b,h),jet(3,v,3,b,h)
    c = r+M*((s-r)*I).rem(K)
    a,P = A,b*Y**11-h*c
    assert (one+Y*c*P).rem(a).is_zero
    rev = []
    for j in range(23,0,-1):
        assert (a.degree(),P.degree()) == (j//2,(j-1)//2)
        if j%2:
            x = P.LC()/a.LC()
            P -= x*a
        else:
            x = a.LC()/P.LC()
            a -= x*Y*P
        rev.append(x)
    w = tuple(reversed(rev))
    assert (a,P)==(one,zero)
    assert tuple(int(x.p)*pow(int(x.q),-1,7)%7 for x in w)==seed
    full = w+tuple(x/h if j%2 else x*h for j,x in enumerate(w,1))
    return tuple(Fraction(int(x.p),int(x.q)) for x in full)

pairs = [(2,4),(-5,-3),(9,4),(2,11),(-5,4),(9,-3),(2,-3),
         (16,11),(-5,11),(9,11),(2,25),(-12,18)]
words = [word(*pair) for pair in pairs]
N = [prod(abs(x.numerator)*x.denominator for x in full) for full in words]
G = gcd(*N)
assert G == 2**84*3**67*5**23*23**2

def valuations(g):
    out = []
    for p in (2,3,5,23):
        e = 0
        while g%p == 0:
            g //= p
            e += 1
        out.append(e)
    return tuple(out),g

# Find shortest subfamilies containing the prescribed base lift.
# Break ties by choosing the smallest gcd, then input order.
support_witness = exact_witness = None
for size in range(2,len(pairs)+1):
    for rest in combinations(range(1,len(pairs)),size-1):
        idx = (0,)+rest
        g = gcd(*(N[i] for i in idx))
        if valuations(g)[1] == 1:
            candidate = (size,g,idx)
            if support_witness is None or candidate < support_witness:
                support_witness = candidate
            if g == G and (exact_witness is None or candidate < exact_witness):
                exact_witness = candidate
    if exact_witness is not None:
        break
for label,(_,g,idx) in (("prime-support",support_witness),("exact-gcd",exact_witness)):
    print(label, [pairs[i] for i in idx], "exponents at 2,3,5,23:", valuations(g)[0],
          flush=True)

# Check the graph equations themselves for every word in these certificates.
for n in sorted(set(support_witness[2]+exact_witness[2])):
    L,R = [Fraction(0)]*43,[Fraction(0)]*43
    seen = [[],[]]
    for j,x in enumerate(words[n]):
        assert x
        side = j%2
        m,f = (R,L) if side else (L,R)
        seen[side].append(tuple(m))
        m[0] += x
        for i in range(2,43):
            rhs = R[0]*L[i-2] if i%4>=2 else L[0]*R[i-2]
            m[i] = rhs-f[i]
            if i==2 and not side:
                L[1] = L[2]
        assert L[1]==L[2] and R[1]==0
        assert all(L[i]+R[i] == (R[0]*L[i-2] if i%4>=2 else L[0]*R[i-2])
                   for i in range(2,43))
    assert not any(L+R)
    counts = [tuple(len({v[:k+1] for v in side}) for side in seen) for k in (41,42)]
    assert counts == [(23,23),(23,23)]
    print("rational incidence replay",pairs[n],"distinct L/R at k=41,42:",counts,
          "final edge zero",flush=True)
```
