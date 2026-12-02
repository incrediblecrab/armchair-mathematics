```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

q = sp.symbols("q")
P = lambda x: sp.Poly(x, q, domain=sp.ZZ)
A = P(q**15)
B = P(q**6*(4*q**8+7*q**7+8*q**6+10*q**5+8*q**4+7*q**3+4*q**2+3*q+1))
C = P(q**3*(q+1)**2*(3*q**8+2*q**7+6*q**6+5*q**5+7*q**4+4*q**3+4*q**2+2*q+1))
a = P(q**10)
b = P(q**4*(3*q**5+5*q**4+5*q**3+5*q**2+2*q+2))
c = P(q**2*(q+1)**2*(q**2+1)**2)
d = P(q**6)
e = P(q**2*(q+1)*(2*q**2+q+1))
D = P((q-1)**4)

def certificate(name, p):
    coeff = list(map(int,p.shift(2).all_coeffs()))
    print(name, "(degree, minimum shifted coefficient, shifted constant) =",
          (p.degree(),min(coeff),coeff[-1]))
    return min(coeff)>=0 and coeff[-1]>0

# At fixed ell, V*A_m+U*C_m=W*B_m, independent of m.
# Hence 4*A_m*C_m/B_m^2 <= W^2/(U*V).
uvw = []
for i,l in enumerate((P(0),D)):
    Y,Z = B-l*d,C-l*e
    uvw.append((Y*a-A*b,Z*b-Y*c,Z*a-A*c))
    for label,v in zip("UVW",uvw[-1]):
        certificate(f"{label} at endpoint {i}",v)
u,v,w = uvw[0]
U,V,W = uvw[1]
# Homogenize ell=D*s/(1+s), including s=infinity by the leading coefficient.
tests = (4*u*v-5*w*w, 4*(u*V+U*v)-10*w*W, 4*U*V-5*W*W)
sharp = all([certificate(f"4UV-5W^2 Bernstein coefficient {i}",p)
             for i,p in enumerate(tests)])
for i,(m,l) in enumerate(((P(0),P(0)),(P(q-1)*D,P(0)),(P(q)*D,D))):
    for name,p in zip("ABC",(A-m*a,B-m*b-l*d,C-m*c-l*e)):
        certificate(f"{name} at vertex {i}",p)
print("Sharp 4/5 bound certificate:",sharp)

# Leading discriminant and collision ratio on a feasible sequence with actual
# line collapses, rather than borrowing a sequence with ell=0.
y,h = sp.symbols("y h")
scaled = []
for p,i in zip((A.as_expr()-y*q**5*a.as_expr(),
                B.as_expr()-y*q**5*b.as_expr()-h*q**4*d.as_expr(),
                C.as_expr()-y*q**5*c.as_expr()-h*q**4*e.as_expr()),(15,14,13)):
    scaled.append(sp.expand(p).coeff(q,i))
X,Y,Z = scaled
f = sp.expand(Y**2-4*X*Z)
ratio = 4*X*Z/Y**2
print("Leading normalized tuple, m=y*q^5, ell=h*q^4:",scaled)
print("Limiting normalized Delta:",f,"at 4/5:",f.subs(y,sp.Rational(4,5)))
print("Limiting R at 1/2:",ratio.subs(y,sp.Rational(1,2)))

# Independent lattice inversion on a specified configuration.  Use binary
# vector masks for the points, e=32, protected coordinates the low five
# bits.  The only eligible line is {31,32,63}.
def binary_flats(points):
    layers = [{frozenset({0})}]
    while True:
        nxt = set()
        for S in layers[-1]:
            for v in points:
                if v not in S:
                    nxt.add(S.union(x^v for x in S))
        if not nxt:
            return layers
        layers.append(nxt)

def invert(points):
    # A retained flat is indexed by its ambient binary span.  In each
    # interval, K U = zeta^rev for K_st=1+x+...+x^rank(s,t);
    # U_st=(-1)^rank(s,t) H*_st.
    L = binary_flats(points)
    r = len(L)-1
    upper = []
    for k in range(r,-1,-1):
        fresh = []
        for S in L[k]:
            h = [0]*(r-k)+[1]
            for T,j,u in upper:
                if S <= T:
                    for idx,vv in enumerate(u):
                        for i in range(j-k+1):
                            h[idx+i] -= vv
            fresh.append((S,k,h))
        upper.extend(fresh)
    poly = [(-1)**r*v for v in upper[-1][2]]
    assert not poly[-1]
    return [len(row) for row in L],poly[:-1]

for deleted in ((),(31,),(31,63)):
    m,l = len(deleted),int(len(deleted)==2)
    counts,dual = invert(set(range(1,64))-set(deleted))
    gs = [int(p.eval(2)) for p in (A-m*a,B-m*b-l*d,C-m*c-l*e)]
    expanded = [sum(v*comb(5-2*j,i-j) for j,v in enumerate(gs)
                    if 0<=i-j<=5-2*j) for i in range(6)]
    assert dual==expanded
    print("Explicit PG(5,2) deletion",deleted,"flat counts",counts,"H*",dual)
```
