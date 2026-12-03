```python
from math import comb
from fractions import Fraction as Q
import sympy as sp

def C(n,i):
    return comb(n,i) if 0 <= i <= n else 0

def h(m,j,q):
    if q == 0:
        return 2**m - 2*sum(C(m,i) for i in range(j))
    return 2*sum((-1)**(q-1-i)*C(q-1,i)*C(m-q,j-1-i) for i in range(q))

for m in range(2, 15, 2):
    bad, worst = [], Q(0)
    for l in range(1,m//2+1):
        for k in range(l):
            J = max((q for q in range(1,m,2) if h(m,k,q)!=h(m,l,q)),default=0)
            den = 2**(m+1)
            x = Q(h(m,k,1)+h(m,l,1),den)
            z = Q(h(m,k,0)+h(m,l,0),den)
            w = Q(h(m,k,0)-h(m,l,0),den)
            if J:
                bound = z*z+w*w+(m*x)**2/J
                worst = max(worst,bound)
                if bound>1: bad.append((k,l,J,bound))
            else: bad.append((k,l,0))
    print(m, "bad",bad,"max",worst)

# Per-slice Parseval: use levels 1,m; 2,m-1; 3,m-2.
# Relative to the singleton, their absolute coefficients are 1, |t|/d,
# |t^2-d|/[d(d-1)] respectively. Check complementary levels exactly.
for m in range(6,43):
    d=m-1
    for j in range(1,(m+1)//2+1):
        t=m+1-2*j
        for q,a in [(1,1),(2,Q(t,d)),(3,Q(t*t-d,d*(d-1))),
                    (4,Q(t*(t*t-3*d+2),d*(d-1)*(d-2)))]:
            assert abs(h(m,j,q))==abs(h(m,j,m+1-q))==abs(a*h(m,j,1))
        if t:
            assert h(m,j,m-3)*((d-1)*(d-2)) == h(m,j,m-1)*(t*t-3*d+2)
print("complementary-level identities checked")
m,s,y = sp.symbols("m s y")
d=m-1
L=m+1 + m*(m+1)*s/(2*d**2) + m*d*(m+1)*(s-d)**2/(6*d**2*(d-1)**2)
print("L'(1):",sp.factor(sp.diff(L,s).subs(s,1)))
gap=sp.factor(L.subs(s,1)-m**2/(m-3))
print("gap at s=1:",gap)
print("gap numerator at m=12+y:",sp.Poly(sp.fraction(gap)[0].subs(m,12+y),y))
```
