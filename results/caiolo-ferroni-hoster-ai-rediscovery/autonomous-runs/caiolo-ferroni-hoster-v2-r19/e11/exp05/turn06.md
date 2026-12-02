```python
from itertools import combinations
from math import prod
import sympy as sp

q = sp.symbols("q", positive=True)
s = (q+1)*(q*q+1)
h = q*q+q+1
p = (q*q+1)*h
D = q*(q*q-1)/2
i = (q+1)**2
w = i*(q-1)/2
m = (q+1)/2

def flags(n, empty_lines, singleton_lines, empty_planes, line_planes):
    L = q**3*s - empty_lines - singleton_lines
    I = n*s - singleton_lines
    f = {():1, (1,):n, (2,):L, (1,2):I,
         (3,):q*q*p-empty_planes-line_planes,
         (1,3):n*p-q*line_planes, (2,3):L*h-line_planes,
         (1,2,3):I*h-q*line_planes}
    for T,v in list(f.items()):
        f[T+(4,)] = v*(q*s,s,h,q+1)[T[-1] if T else 0]
    return f

def straight_flags():
    # A nonhorizontal k-flat has m retained parallel fibers, so spans.
    # A horizontal k-flat has either its entire trace or an empty trace.
    f = {():1}
    for k in range(4):
        for T,v in list(f.items()):
            if T:
                d = k+1-T[-1]
                dim = 5-T[-1]
                extensions = sp.cancel(prod(q**dim-q**j for j in range(d)) /
                                       sp.sympify(prod(q**d-q**j for j in range(d))))
                f[T+(k+1,)] = v*extensions
            else:
                f[(k+1,)] = (q**(4-k)*(1,s,p,s)[k]
                              - (q-m)*q**(3-k)*(1,h,h,1)[k])
    return f

def gamma(f):
    def H(x):
        Q = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(6)]
        return sp.expand(sum(v*prod(-Q[b-a] for a,b in zip((0,)+T,T)) *
                             ((-x)**(5-(T or (0,))[-1])-Q[5-(T or (0,))[-1]])
                             for T,v in f.items()))
    A,C,h1 = [H(x) for x in (0,-1,1)]
    return A,sp.expand((h1-16*A-C)/4),C

profiles = {"bent": (q**3*m, q**2*(q**2-1)/2, q**4*m, 0, q**2*(q+1))}
for z in (0,1):
    profiles["det z="+str(z)] = (
        D*(q-1) + z*(q**3+q**2-q),
        i*((q-1)**2/2+(1-z)*(2*q-1))+(1-z)*D*q*q,
        z*D*q*q, (1-z)*(2*(q+1)+w), z*w)

J = {}
for name,f in [(name,flags(*args)) for name,args in profiles.items()] + [("straight",straight_flags())]:
    A,B,C = gamma(f)
    F = sp.Poly(2*(q*B-2*A-q*q*C),q)
    base = 7
    deg = F.degree()
    loss = sum(-c*base**j for (j,),c in F.terms() if c<0)
    print(name, "2(qB-2A-q^2 C) ascending", F.all_coeffs()[::-1],
          "leading coefficient", F.LC(), "negative coefficient loss at 7", loss,
          "lower bound after division by q^degree:", F.LC()-loss/sp.Integer(base)**deg)
    assert F.LC()-loss/sp.Integer(base)**deg > 1
    J[name] = sp.cancel(4*A*C/B**2)
    if name == "straight":
        for v,ref in ((3,(16640,50781,11438)),(5,(3714048,4659181,537723)),
                      (7,(118195200,92051017,7211180))):
            assert tuple(P.subs(q,v) for P in (A,B,C))==ref

gap = sp.factor(J["straight"]-J["bent"])
print("straight minus bent asymptotic:",sp.series(gap,q,sp.oo,5))
num,den = sp.fraction(gap)
for label,F in (("numerator",num),("denominator",den)):
    c, factors = sp.factor_list(F)
    assert c>0
    sig = []
    for fac, power in factors:
        u = sp.symbols("u")
        shift = sp.Poly(fac.subs(q,5+u),u)
        sig.append((shift.degree(), power, min(shift.all_coeffs())))
    print("straight minus bent", label, "factor (degree,power,min shifted coefficient) =",sig)
    assert all(v>0 for _,_,v in sig)
```
