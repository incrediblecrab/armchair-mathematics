```python
from functools import cache
from itertools import product
import sympy as sp
from sympy.polys.rings import ring

R, q, Q = ring("q,Q", sp.ZZ)
one, zero = R.one, R.zero
top = (4, 4, 1)
def rank(t):
    return 6 if t == top else t[0] + t[1] - t[2]

types = sorted([(i,j,h) for h in (0,1)
                for i,j in product(range(h,4+h), repeat=2)
                if i+j-h < 6] + [top], key=rank)

@cache
def gaussian(side,n,d):
    if not 0 <= d <= n:
        return zero
    if d == 0 or d == n:
        return one
    z = (q,Q)[side]
    return gaussian(side,n-1,d-1) + z**d * gaussian(side,n-1,d)

@cache
def count(t,s):
    a,b,c = t
    i,j,h = s
    if h > c or not (0 <= i-h <= a-c and 0 <= j-h <= b-c):
        return zero
    return (q**((c-h)*(i-h)) * Q**((c-h)*(j-h))
            * gaussian(0,a-c,i-h) * gaussian(1,b-c,j-h))

@cache
def flags(t,mask):
    if not mask:
        return one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum((count(t,s)*flags(s,rest) for s in types
                if rank(s) == r and count(t,s)), zero)

beta = [flags(top,m) for m in range(32)]
for bit in (1,2,4,8,16):
    for m in range(32):
        if m & bit:
            beta[m] -= beta[m ^ bit]

g = [sum((beta[31 ^ m] for m in range(16)
          if not (m & (m << 1)) and m.bit_count() == j), zero)
     for j in range(3)]
A,B,C = g
D = B**2 - 4*A*C
assert all(all(p.get((j,i),0) == v for (i,j),v in p.items()) for p in [*g,D])

def ev(p,a,b):
    return sum(int(v)*a**i*b**j for (i,j),v in p.items())

print("Gamma coefficient tables: each row is (i; coefficients of Q^0,... in [q^i])")
for name,p in zip("ABC",g):
    print(name, [(i,[int(p.get((i,j),0)) for j in range(p.degree(Q)+1)])
                 for i in range(p.degree(q)+1)])

for a,b in [(2,4),(2,8),(2,16),(3,9),(4,16)]:
    print("q,Q; Gamma; D:",a,b,[ev(p,a,b) for p in g],ev(D,a,b))

# Independent specialization of Definitions 2.4, 2.8 and 3.1.
# Row = upper type, column = lower type; convolution reverses matrix order.
Z = sp.Matrix([[ev(count(t,s),2,4) for s in types] for t in types])
Mu = Z.inv()
ranks = list(map(rank,types))
for x in (0,2,3,4,5,6):
    Mrev = sp.Matrix(len(types),len(types),lambda i,j:
        Mu[i,j]*x**(ranks[i]-ranks[j]) if Mu[i,j] else 0)
    Xrev = Z*Mrev
    Kbar = sp.Matrix(len(types),len(types),lambda i,j:
        -1 if i == j else
        (-1)**(ranks[i]-ranks[j])*Xrev[i,j]/(x-1) if Xrev[i,j] else 0)
    H = -Kbar.lower_triangular_solve(sp.eye(len(types))[:,0])[-1]
    assert H == sum(ev(p,2,4)*x**j*(1+x)**(5-2*j) for j,p in enumerate(g))
print("Definition-level H*(2,4) verified at six distinct x.")

def stats(p):
    return (len(p), sum(v < 0 for v in p.values()), int(min(p.values())),
            int(p.get((0,0),0)))

for label,a,b in [("raw",q,Q), ("q=2+u,Q=2+v",2+q,2+Q),
                  ("q=2+u,Q=q^2+v",2+q,(2+q)**2+Q)]:
    p = sum((v*a**i*b**j for (i,j),v in D.items()),zero)
    print(label, "terms, negative terms, min nonzero coeff, constant:",stats(p))
    if all(v >= 0 for v in p.values()) and (p.get((0,0),0) or label=="raw"):
        break

z = sp.Symbol("z")
for a in (2,3,4,5,7,8,9,11,13,16,25,32,49,64):
    p = sp.Poly(ev(D,a,z),z)
    intervals = p.intervals(eps=sp.Rational(1,100),inf=0)
    print("q, nonnegative D-root isolators, sign at q^2:",
          a,intervals,sp.sign(p.eval(a*a)))
    if intervals:
        k = 2
        while a**k <= max(a*a,intervals[-1][0][1]*a):
            if p.eval(a**k) < 0:
                print("HIT",a,k,[ev(f,a,a**k) for f in g],p.eval(a**k))
            k += 1
```
