```python
import sympy as S
from collections import Counter

z, v = S.symbols("z v")
Z = S.Poly(z, z, v, domain=S.ZZ)
V = S.Poly(v, z, v, domain=S.ZZ)

# Certify polynomial positivity on z,v >= 0. If needed, split either
# coordinate into [0,1] and [1,infinity); denominators cleared are positive.
def split(P, axis):
    d = P.degree(axis)
    X = (Z,V)[axis]
    Y = (V,Z)[axis]
    grouped = {}
    for powers,c in P.terms():
        e,f = powers[axis],powers[1-axis]
        grouped[e] = grouped.get(e,0) + c*Y**f
    low = sum(A*X**e*(1+X)**(d-e) for e,A in grouped.items())
    high = sum(A*(1+X)**e for e,A in grouped.items())
    return low, high

def certify(name, P):
    pending = [(P,"")]
    leaves = []
    while pending:
        A,path = pending.pop()
        coeff = A.coeffs()
        if min(coeff)>0 and A.eval({z:0,v:0})>0:
            leaves.append((path,len(coeff),min(coeff)))
            continue
        if len(path)==6:
            print(name, "coefficient test inconclusive on",path,
                  "first negative terms",[(e,c) for e,c in A.terms() if c<0][:4])
            return
        lo,hi = split(A,len(path)%2)
        pending.extend([(lo,path+"0"),(hi,path+"1")])
    print(name, "strictly positive;",
          "degrees",P.degree_list(), "certificate charts",leaves)

# No matching, clique, or hub edge. For all shared counts s>=1, let
# x=a+s >= y=b+s, r=sqrt(x/y), w=y/s, g=rw, u=r+1/r, alpha=1-1/sqrt(2).
# The squared extreme eigenvalues are (x+y+sqrt((x-y)^2+4s^2))/2.
# Edge counting gives R=(sqrt(x)+sqrt(y))*(1-alpha/g). Consequently
# (R^2-T)/s - (3-8*alpha) =
# sqrt(4+w^2*(r^2-1)^2) - [2+(g+2*alpha)*(u-2)-alpha^2*(u+2)/g].
# Upper-bound the bracket using 2*alpha < 3/5 and alpha^2 > 1/12.
# B is this upper bound times 60*r^2*w.
r,w = 1+Z,1+V
B = 120*r**2*w + 60*r**2*w**2*(r-1)**2 + 36*r*w*(r-1)**2 - 5*(r+1)**2
P = (60*r**2*w)**2*(4+w**2*(r**2-1)**2)-B**2
certify("shared leaves: R^2-T > (4*sqrt(2)-5)*s",P)

# No matching, clique, or shared leaves; the hubs are joined by one edge.
# With x=sqrt(a+1)>=y=sqrt(b+1), R=N/(xy). The two positive squared
# quotient roots solve t^2-(a+b+1)t+ab=0 (a zero root is harmless).
# Thus T=2*x^2+2*y^2-3-sqrt(H).
y = 1+V
x = y+Z
N = (x+y)*(x*y-1)+1
H = (x**2-y**2)**2+2*(x**2+y**2)-3
B = (4*(x**2+y**2)-5)*(x*y)**2-2*N**2
P = 4*(x*y)**4*H-B**2
certify("hub edge only: R^2-T > 1/2",P)

# Exact near-minimal examples for comparison with the finite grids.
k,s = S.symbols("k s", positive=True)
alpha = 1-1/S.sqrt(2)
R = 2*(k+s/S.sqrt(2))/S.sqrt(k+s)
T = 4*k+s
print("equal private counts, shared leaves: identity remainder",
      S.simplify(R**2-T-(4*S.sqrt(2)-5)*s-4*alpha**2*s**2/(k+s)))
print("C5: R^2-T =", S.simplify(S.Rational(25,4)-15+9+
                                (1-(1+S.sqrt(5))/2)**2))
```
