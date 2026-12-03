```python
import sympy as s
from functools import cache

Q = s.Rational
a = Q(1, 2)
t = s.symbols('t')

@cache
def leg(i):
    return s.Poly(s.legendre(i, 2*t-1), t, domain=s.QQ)

@cache
def moment(j, i):
    return sum(c*a**(d+j+1)/(d+j+1) for (d,), c in leg(i).terms())

def seed(n):
    # Project 1 onto degree <= m with all moments 0,...,n+2 zero on [0,a].
    d = n+3
    G = s.zeros(d)
    cols = []
    for m in range(128):
        b = s.Matrix([moment(j, m) for j in range(d)])
        cols.append(b)
        G += (2*m+1)*b*b.T
        if m < d:
            continue
        y = G.inv()*cols[0]
        mass = 1 - (cols[0].T*y)[0]
        if mass >= (1-a)*(1-Q(1,n)):
            coeff = [int(i == 0) - (2*i+1)*(v.T*y)[0]
                     for i,v in enumerate(cols)]
            assert sum(c*c/(2*i+1) for i,c in enumerate(coeff)) == mass
            assert s.Matrix.hstack(*cols)*s.Matrix(coeff) == s.zeros(d,1)
            p = sum((c*leg(i) for i,c in enumerate(coeff)),s.Poly(0,t))
            return m, mass, p
    raise ValueError(f'degree cap at n={n}')

def pairing(p,q):
    return sum(c/Q(d+1) for (d,),c in (p*q).terms())

u = s.Poly(1,t)
basis = []
def adjoin(p):
    for w,norm2 in basis:
        p -= (pairing(p,w)/norm2)*w
    if not p.is_zero:
        basis.append((p,pairing(p,p)))

def gap2():
    return 1-sum(pairing(u,w)**2/h for w,h in basis)

adjoin(s.Poly(t,t))
adjoin(s.Poly(t**2,t))
assert gap2() == Q(1,9)
for n in (2,3,4):
    m,mass,p = seed(n)
    for k in range(n+1):
        adjoin(p)
        p = p.integrate()
    g = gap2()
    assert Q(1,18) <= g <= Q(1,9)
    print("n, degree, floor(10^6 * squared normalized anchor), "
          "floor(10^6 * cumulative squared gap):",
          n, m, int(10**6*mass), int(10**6*g))
```
