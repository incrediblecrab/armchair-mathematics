```python
import sympy as sp

# Stronger star target: R - (lambda_2+1) > C for every t>=2 and h>=1,
# not just at the sampled parameters. Try q=k+8ht/[5(k-1)] as separator.
a, b, z = sp.symbols("a b z")
def poly(x):
    return sp.Poly(x, a, b, z, domain=sp.ZZ)

t, h, isolates = poly(a+2), poly(b+1), poly(z)
k = 1+h*(t+1)+isolates
p = t+1
N, D = 8*h*t, 5*(k-1)
pole = (k-p)*D+N
P = (N*N+(k+1)*N*D+D*D)*pole - 4*h*t*D**3

# B replaces each edge weight of R by 2/(deg(u)+deg(v)).
# Compute B-C-q from degree classes over positive denominators.
classes = [(k-1,isolates), (k,1+h*t), (k-1+t,h)]
terms = [(poly(1),k), (-k,poly(1)), (-N,D)]
for i,(v,c) in enumerate(classes):
    terms.append((c*(c-1),v))
    for w,m in classes[:i]:
        terms.append((4*c*m,v+w))
terms.extend([(4*h*t,k+p), (4*h*t,k-1+t+p)])
num, den = poly(0), poly(1)
for n,d in terms:
    g = den.gcd(d)
    m = d.exquo(g)
    num, den = num*m+n*den.exquo(g), den*m
for label, v in (("q-p numerator",pole), ("P(q) numerator",P),
                 ("B-C-q denominator",den), ("B-C-q numerator",num)):
    cs = v.coeffs()
    print(label, "constant", v.TC(), "min nonzero coefficient", min(cs),
          "negative coefficients", sum(1 for c in cs if c<0))

# Generic backup covering both group types: applying the tangent at k-1
# to all spoke-clique weights and 2/(k-1+3t) to each spoke-to-F adjacency
# gives R-C-k >= [3khS(k-1-t)-(k-1+3t)]/[k(k-1)(k-1+3t)].
for kind,S in (("clique",t*(t+1)), ("star",2*t)):
    v = 3*k*h*S*(k-1-t)-(k-1+3*t)
    print(kind, "R-C-k lower bound numerator: constant", v.TC(),
          "min nonzero coefficient", min(v.coeffs()))
    assert v.TC()>0 and min(v.coeffs())>0

# Check the first two corrections to the sharp limiting gap. Use u=1/sqrt(k)
# and t=2,h=1 (the proposed sharpness witnesses). The implicit cubic has
# a root y=k-u^2+O(u^4), as verified by its rescaling below.
u, v = sp.symbols("u v", positive=True)
K = u**-2
for kind, p, groups in (("clique",4,[(2,3)]), ("star",3,[(2,1),(1,2)])):
    S = sum(r*c for r,c in groups)
    counts = {0: K-4, 1: sp.Integer(1)}
    for r,c in groups:
        counts[r] = counts.get(r,0)+c
    RminusC = u**2
    for i,(r,c) in enumerate(counts.items()):
        A = 1+(r-1)*u**2
        RminusC += c*(c-1)*u**2/A
        for s,m in list(counts.items())[:i]:
            RminusC += 2*c*m*u**2/sp.sqrt(A*(1+(s-1)*u**2))
    for r,c in groups:
        RminusC += 2*c*r*u/sp.sqrt(p*(1+(r-1)*u**2))
    x = v*u**2
    scaled = sp.expand(u**2*((x*x+(K+1)*x+1)*(K+x-p)-2*S))
    print(kind, "scaled root equation at u=0:", scaled.subs(u,0),
          "R-C-y expansion:", sp.series(RminusC-K+u**2,u,0,3))
```
