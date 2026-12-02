```python
from itertools import combinations
from math import prod
from fractions import Fraction
import sympy as sp

q = sp.symbols("q")
s = (q+1)*(q*q+1)
h = q*q+q+1
m = (q+1)/2
i = (q+1)**2
D = q*(q*q-1)/2
w = i*(q-1)/2

def gaussian(n, k):
    return sp.cancel(sp.sympify(prod(q**(n-j)-1 for j in range(k))) /
                     prod(q**(k-j)-1 for j in range(k)))

# For q >= 7 each missing flat has empty, singleton, or full-line trace.
# Compute flag counts by extending a lower chain in the ambient space
# and subtracting the chains in each of these three kinds of trace.
profiles = {
    "bent": (q**3*m, [(q*q*(q*q-1)/2, q**4*m, 0), (0, 0, q*q*(q+1)), (0,0,0)]),
    "straight": (q**3*m, [((q-m)*q**(3-k)*gaussian(3,k), 0, 0) for k in (1,2,3)])
}
for z in (0,1):
    profiles["det"+str(z)] = (
        D*(q-1)+z*(q**3+q*q-q),
        [(i*((q-1)**2/2+(1-z)*(2*q-1))+(1-z)*D*q*q, z*D*q*q, 0),
         ((1-z)*(2*(q+1)+w), 0, z*w), (0,0,0)]
    )

def gamma(n, missing):
    f = {(): 1, (1,): n}
    for k,(empty,point,line) in enumerate(missing,1):
        loss = {():empty+point+line, (1,):point+q*line, (2,):line, (1,2):q*line}
        for T,v in list(f.items()):
            num = (q**(4-k)*gaussian(4,k) if not T else
                   gaussian(5-T[-1],k+1-T[-1]))
            f[T+(k+1,)] = sp.expand(v*num - loss.get(T,0))
    def beta(T):
        return sum((-1)**(len(T)-k)*f[U]
                   for k in range(len(T)+1) for U in combinations(T,k))
    return tuple(sp.Poly(v,q,domain=sp.QQ) for v in (
        beta((1,2,3,4)), sum(beta(T) for T in ((2,3,4),(1,3,4),(1,2,4))), beta((2,4))))

def sign_certificate(P):
    shifted = P.shift(7)
    if min(shifted.all_coeffs()) > 0:
        return ("all shifted coefficients positive", shifted.degree())
    return ("value at 7", P.eval(7), "distinct roots in [7,infinity)",
            P.count_roots(7,sp.oo))

G = {name:gamma(*args) for name,args in profiles.items()}
J = {name:(4*A*C,B**2) for name,(A,B,C) in G.items()}
order = ("det0","bent","det1","straight")

for left,right in zip(order,order[1:]):
    n1,d1 = J[left]
    n2,d2 = J[right]
    diff = n2*d1-n1*d2
    den = d1*d2
    print("J_"+right+" minus J_"+left, "numerator:", sign_certificate(diff),
          "leading asymptotic term:", diff.LC()/den.LC()*q**(diff.degree()-den.degree()))
for name,(n,d) in J.items():
    print(name, "J' numerator:", sign_certificate(n.diff()*d-n*d.diff()))

seeds = {
    3: [(1387,7813,2265), (14569,44988,9493), (16648,49245,10297), (16640,50781,11438)],
    5: [(1676051,3013777,412861), (3559346,4537462,518971),
        (3714096,4671037,530581), (3714048,4659181,537723)],
    7: [tuple(int(P.eval(7)) for P in G[name]) for name in order]
}
for v,rows in seeds.items():
    pressures = [Fraction(4*A*C,B**2) for A,B,C in rows]
    print(v, "pressure order:", sorted(zip(pressures,order)),
          "floor(10000 J) in proposed order:", [int(10000*x) for x in pressures])
    assert max(pressures) < Fraction(1,2)
```
