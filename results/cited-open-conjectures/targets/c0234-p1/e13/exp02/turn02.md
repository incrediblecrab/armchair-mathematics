```python
from fractions import Fraction
from math import gcd, prod
from sympy import Poly, QQ, Rational as Q, primerange, symbols

y = symbols("y")
def poly(x):
    return Poly(x, y, domain=QQ)

Y, one, zero = poly(y), poly(1), poly(0)
M, K = (Y-1)**8, (Y-3)**3
I = M.invert(K)
A = (1-Y)**8 * (1-Q(1,3)*Y)**3
w7 = (1,1,2,6,6,5,4,1,5,5,5,5,2,2,4,4,2,2,3,6,6,1,4)

def mod7(x):
    return int(x.p)*pow(int(x.q), -1, 7) % 7

def jet(t, v, m, b, h):
    T = Y+t
    c = poly(v)
    slope = t*(b*t**11-2*h*v)
    assert mod7(slope) == {1:2, 3:6}[t]
    def residual():
        return one + b*T**12*c - h*T*c*c
    assert residual().nth(0) == 0
    for j in range(1, m):
        c -= residual().nth(j)/slope * Y**j
    assert residual().rem(Y**m).is_zero
    return c.compose(Y-t)

def lift(u, v):
    u, v = Q(u), Q(v)
    h = (3**11/u - 1/(3*v))/(3**11*u-v)
    b = h*u-1/u
    assert mod7(b) == mod7(h) == 4
    c1, c3 = jet(1,u,8,b,h), jet(3,v,3,b,h)
    c = c1 + M*((c3-c1)*I).rem(K)
    assert c.degree() < 11 and c.eval(1) == u and c.eval(3) == v
    P = b*Y**11-h*c
    D = (one+Y*c*P).exquo(A)
    a, p, rev = A, P, []
    for j in range(23,0,-1):
        assert (a.degree(),p.degree()) == (j//2,(j-1)//2)
        if j % 2:
            x = p.LC()/a.LC()
            p -= x*a
        else:
            x = a.LC()/p.LC()
            a -= x*Y*p
        rev.append(x)
    w = tuple(reversed(rev))
    assert (a,p) == (one,zero) and tuple(map(mod7,w)) == w7
    a,p,e,d = one,zero,zero,one
    for j,x in enumerate(w,1):
        if j % 2:
            p,d = p+x*a,d+x*Y*e
        else:
            a,e = a+x*Y*p,e+x*d
    assert (a,p,e,d) == (A,P,c,D) and p+h*e == b*Y**11
    full = w + tuple(x/h if j%2 else x*h for j,x in enumerate(w,1))
    return h,b,tuple(Fraction(int(x.p),int(x.q)) for x in full)

def describe(n):
    factors = {}
    for p in primerange(2,2000):
        while n % p == 0:
            factors[p] = factors.get(p,0)+1
            n //= p
    return factors, n if n.bit_length()<1200 else ("remaining bits",n.bit_length())

pairs = [(2,4),(-5,-3),(9,4),(2,11),(-5,4),(9,-3),(2,-3),
         (16,11),(-5,11),(9,11),(2,25),(-12,18)]
G = 0
for i,(u,v) in enumerate(pairs):
    h,b,word = lift(u,v)
    N = prod(abs(x.numerator)*x.denominator for x in word)
    G = gcd(G,N)
    if i == 0:
        base = word
        print("base h,b:",h,b,"full letter-product bits:",N.bit_length(),flush=True)
    else:
        print("pair", (u,v), "running gcd (small factors, cofactor):", describe(G),flush=True)

k = 42
L,R = [Fraction(0)]*(k+1),[Fraction(0)]*(k+1)
seen = [set(),set()]
for j,x in enumerate(base):
    side = j%2
    m,f = (R,L) if side else (L,R)
    seen[side].add(tuple(m))
    m[0] += x
    for s in range(2,k+1):
        rhs = R[0]*L[s-2] if s%4 >= 2 else L[0]*R[s-2]
        m[s] = rhs-f[s]
        if s == 2 and not side:
            L[1] = L[2]
    assert L[1] == L[2] and R[1] == 0
    assert all(L[s]+R[s] == (R[0]*L[s-2] if s%4>=2 else L[0]*R[s-2])
               for s in range(2,k+1))
print("base rational (1) replay: distinct L/R, final nonzeros:",
      tuple(map(len,seen)),sum(bool(x) for x in L+R))
assert tuple(map(len,seen)) == (23,23) and not any(L+R)
```
