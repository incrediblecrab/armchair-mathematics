```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import prod
import sympy as s

q = s.symbols("q")
Q = s.Poly(q, q, domain=s.ZZ)
one = Q**0
zero = 0*Q

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k) + Q**(n-k)*gaussian(n-1, k-1)

types = [t for t in product(range(3), range(6), range(6)) if 1 <= sum(t) <= 5]

@cache
def multiplicity(parent, child):
    d, a, b = parent
    c, i, j = child
    if c > d or i > a or j > b:
        return zero
    return gaussian(d,c)*gaussian(a,i)*gaussian(b,j)*Q**((d-c)*(i+j))

@cache
def flags(parent, mask):
    if not mask:
        return one
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum((multiplicity(parent,t)*flags(t,rest) for t in types
                if sum(t) == k and all(i <= j for i,j in zip(t,parent))), zero)

# Coefficient of each flag f-number in each gamma entry, by Theorem 4.9.
stable = [u for u in range(16) if not (u & (u << 1))]
def weight(mask, h):
    return sum((-1)**((31 ^ u).bit_count() - mask.bit_count())
               for u in stable if u.bit_count() == h and not (mask & u))

# Collect flags by the type of the largest proper flat. Only its multiplicity
# in the ambient parent changes when the complementary dimensions change.
local = {}
for t in types:
    bit = 1 << (sum(t)-1)
    local[t] = tuple(sum((weight(bit|rest,h)*flags(t,rest) for rest in range(bit)),zero)
                     for h in range(3))
empty = tuple(weight(0,h) for h in range(3))

g = tuple(sum((multiplicity((2,2,3),t)*p[h] for t,p in local.items()), empty[h]*one)
          for h in range(3))
direct = tuple(sum((weight(mask,h)*flags((2,2,3),mask) for mask in range(32)),zero)
               for h in range(3))
assert g == direct
D = g[1]**2 - 4*g[0]*g[2]
print("(m,n)=(2,3), gamma entries:", [s.factor(z.as_expr()) for z in g])
print("Delta factorization:", s.factor(D.as_expr()))
roots = D.intervals(inf=2, eps=s.Rational(1,10000))
print("All Delta root isolators in [2,infinity), with multiplicities:", roots)
left = s.Integer(2)
for (lo,hi),mult in roots:
    if left < lo:
        print("Delta sign between isolators", left, lo, s.sign(D.eval((left+lo)/2)))
    left = hi
print("Delta sign beyond last isolator:", s.sign(D.eval(left+1)))
print("At q=2: gamma =", tuple(int(z.eval(2)) for z in g), "Delta =", D.eval(2))
print("Limit of Delta/gamma1^2 as q grows:",
      s.limit(D.as_expr()/g[1].as_expr()**2,q,s.oo))

@cache
def G(v,n,k):
    if k > n:
        return 0
    return prod(v**n-v**j for j in range(k)) // prod(v**k-v**j for j in range(k))

def scan(v, limit):
    rows = []
    for (c,i,j),p in local.items():
        factor = G(v,2,c)*v**((2-c)*(i+j))
        rows.append((i,j,tuple(factor*int(z.eval(v)) for z in p)))
    best = None
    for m in range(2,limit+1):
        for n in range(m,limit+1):
            a,b,c = empty
            for i,j,(u,w,z) in rows:
                k = G(v,m,i)*G(v,n,j)
                a += k*u
                b += k*w
                c += k*z
            assert min(a,b,c) > 0
            delta = b*b-4*a*c
            if (m,n) == (2,3):
                assert (a,b,c) == tuple(int(p.eval(v)) for p in g)
            if delta < 0:
                return ("COUNTEREXAMPLE",v,m,n,(a,b,c),delta)
            ratio = Fraction(delta,b*b)
            if best is None or ratio < best[0]:
                best = (ratio,m,n)
    return best

fields = (2,3,4,5,7,8,9,11,13,16,25,32,49,64,101,256,1024)
for v in fields:
    result = scan(v,24)
    if result[0] == "COUNTEREXAMPLE":
        print(result)
        break
    ratio,m,n = result
    print("q =",v,"all 2 <= m <= n <= 24 pass; smallest Delta/gamma1^2 at",
          (m,n),"in exact interval",
          (int(ratio*10**6), int(ratio*10**6)+1), "/ 10^6")
```
