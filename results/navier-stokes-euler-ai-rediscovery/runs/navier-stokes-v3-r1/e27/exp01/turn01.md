```python
import sympy as s
from functools import lru_cache
from math import comb, factorial

w, v = s.symbols("w v")  # v is the Laurent partner of w
x = (w+v)/2
h = {2: x**2/4-(w-v)**2/4}
h[3] = x**3/6 + 7*x*(w-v)**2/8
ex = s.expand

@lru_cache(None)
def moment(a, b):
    if (a+b) % 2:
        return 0
    k = (a+b)//2
    return s.Rational(sum(comb(a,k-i)*comb(b,i)*3**(k-i+b-i)
                          for i in range(max(0,k-a),min(k,b)+1)), 2**(a+b))

def avg(p):
    return sum(c*moment(a,b) for (a,b),c in s.Poly(p,w,v).terms())

def invlap(p):
    return sum(c*w**(a+1)*v**(b+1)/(4*(a+1)*(b+1))
               for (a,b),c in s.Poly(p,w,v).terms())

def step(prev, older):
    xx = s.diff(prev,w,2) + 2*s.diff(prev,w,v) + s.diff(prev,v,2)
    return invlap(-2*x*xx - 25*older)

# [r^l](1+sum h[i+2]r^i)^a via H G' = a H' G.
def ring_coeffs(a, eps, L):
    G = [s.Integer(1)]
    for l in range(1,L+1):
        G.append(ex(sum(((a+1)*i-l)*h.get(i+2,0)*G[l-i]
                        for i in range(1,l+1))/l))
    return [ex(x**eps * (sum((-2*x)**i*G[l-i] for i in range(l+1))
                         if eps else G[l])) for l in range(L+1)]

for m in range(4,7):
    n, eps = (m+1)//2, m%2
    h[m] = step(h[m-1],h[m-2])
    J = avg(x**eps*w**m)
    target = -s.Rational(5**(n-1),2) if eps else 0
    A = (avg(ring_coeffs(-n,eps,m-2)[-1])-target)/(n*J)
    h[m] = ex(h[m]+A*(w**m+v**m)/2)

def normalized_slope(m,j):
    n, eps, d = (m+1)//2, m%2, m-j
    R = ring_coeffs(-n-1,eps,j)
    # By w <-> v symmetry the two branches of U_d have equal averages.
    older, prev = 0, w**d
    total = avg(R[j]*prev)
    for k in range(1,j+1):
        older, prev = prev, step(prev,older)
        total += avg(R[j-k]*prev)
    return -total/(avg(x**eps*w**m)*s.prod(range(d+1,m+1)))

c = s.Rational(461,216)
for j in range(1,5):
    predicted = (-1)**(j+1)*c**j/factorial(j)
    print("lag", j, "candidate limit", predicted)
    for m in (60,61,240,241):
        print(m, float(normalized_slope(m,j)))
```
