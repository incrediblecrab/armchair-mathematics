```python
from itertools import combinations
from math import comb, gcd, prod
from sympy import Poly, Rational, Symbol, factorint

T = (0, 1, 11, 13, 30, 45)
S = (0, 1, 11, 13, 20, 29, 30, 37, 45, 48, 51, 52, 56)
p = 7
X = Symbol("X")
L = prod(T[1:])
E = tuple(-L//i for i in T[1:])
c = prod(int(r)**(int(v)//2) for r, v in factorint(gcd(*E)).items())
E = tuple(e//c**2 for e in E)
y = L**2//c**5
assert prod(-e for e in E) == y*y
assert len(set(e % p for e in E)) == 5 and y % p
assert len(set(i % p for i in T)) > (p+1)//2

# P=(0,y) on Y^2=f(X) is one of the two original infinities.
# Yield the reduced Mumford representation of j[P-infinity], starting at j=0.
def multiples(mod=None):
    def poly(a):
        return Poly(a, X, modulus=mod) if mod else Poly(a, X, domain="QQ")
    def div(a, b):
        return int(a)*pow(int(b), -1, mod) % mod if mod else Rational(a, b)
    x = poly(X)
    f = prod(x-e for e in E)
    u, v = poly(1), poly(0)
    while True:
        yield u, v
        u0, v0 = u.eval(0), v.eval(0)
        opposite = (int(v0+y) % mod == 0) if mod else (v0 == -y)
        if not u0 and opposite:
            u = u.exquo(x)
            v = v.rem(u)
        else:
            d = div(y-v0, u0) if u0 else div((f-v*v).exquo(u).eval(0), 2*y)
            ell = v+u*d
            u = u*x
            if u.degree() > 2:
                u = (f-ell*ell).exquo(u).monic()
                v = (-ell).rem(u)
            else:
                v = ell.rem(u)
        assert (f-v*v).rem(u).is_zero

def red(z, m):
    a, b = Rational(z).as_numer_denom()
    return int(a)*pow(int(b), -1, m) % m

for n, (u, v) in enumerate(multiples(p)):
    if n and u.degree() == 0:
        break
    assert n < 16*p*p
print("T, p, E, y, order of P mod p:", T, p, E, y, n, flush=True)

for j, (u, v) in enumerate(multiples()):
    if j == 2:
        assert u == Poly(X**2, X, domain="QQ") and v.eval(0) == y
        A_v = v
    if j == n+2:
        break

s, h = u.nth(1), u.nth(0)
assert u.degree() == 2 and u.LC() == 1 and (s or h)
assert red(s,p) == red(h,p) == 0
assert all(red(v.nth(i)-A_v.nth(i),p) == 0 for i in (0,1))
k = 1
while red(s,p**(k+1)) == red(h,p**(k+1)) == 0:
    k += 1
m = p**(k+1)
ds, dh = red(s,m)//p**k, red(h,m)//p**k
f = Poly(prod(X-e for e in E), X)
c0 = pow(2*y,-1,p)
c1 = -int(f.diff().eval(0))*pow(4*y**3,-1,p) % p

# At 2P use u=X^2+sX+h as disk coordinates. For the basis
# (1,X)dX/(2Y), the tangent evaluation is minus the X coefficient
# of (1,X)(X ds+dh)/(2 A_v) mod X^2. Since p>2, the formal
# logarithm of nP divided by p^k has this reduction.
l0, l1 = -(c0*ds+c1*dh) % p, -c0*dh % p
assert l0 or l1
print("p^k, working modulus:", p**k, m)
print("A=2P: u=X^2; v coefficients (linear,constant) mod m:",
      tuple(red(A_v.nth(i),m) for i in (1,0)))
print("B=(n+2)P: u and v coefficients mod m:",
      tuple(red(u.nth(i),m) for i in (2,1,0)),
      tuple(red(v.nth(i),m) for i in (1,0)))
print("ds,dh; c0,c1; scaled log; annihilator coefficients mod p:",
      (ds,dh), (c0,c1), (l0,l1), (l1,-l0 % p))
print("annihilator nonvanishing at both X=0 points:", bool(l1))

if l1:
    # All affine copies in [0,56], including reflections. T contains
    # adjacent indices, so an integral placement has integral dilation.
    placements = set()
    for d in range(1,56//(T[-1]-T[0])+1):
        for shape in (T, tuple(T[-1]-i for i in reversed(T))):
            for b in range(57-d*shape[-1]):
                placements.add(tuple(b+d*i for i in shape))
    placements = sorted(placements)
    assert all(len({i%p for i in P}) > (p+1)//2 for P in placements)
    print("forbidden six-index placements:", len(placements), placements)
    print("placements contained in the supplied survivor:",
          [P for P in placements if set(P) <= set(S)])
    masks = [sum(1<<i for i in P) for P in placements]
    def incidence(start, union, sign):
        total = 0
        for j in range(start,len(masks)):
            U = union | masks[j]
            z = U.bit_count()
            if z <= 13:
                total += sign*comb(57-z,13-z)
                total += incidence(j+1,U,-sign)
        return total
    print("13-subsets of [0,56] excluded by these placements alone",
          "(before overlap with earlier filters):", incidence(0,0,1))
```
