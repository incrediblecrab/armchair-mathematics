```python
from fractions import Fraction as F
from itertools import combinations
from math import prod
from functools import lru_cache
import numpy as np
import sympy as sp

# One parameter through the failures that survived both structural screens.
# KG(9,2): five cycle bags of size 8k, two matching bags of size 9k,
# and all 29 other bags of size 1.
edges = list(combinations(range(9), 2))
cycle = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
pairs = {(5,6), (7,8)}
a = np.array([8 if e in cycle else 9 if e in pairs else 0 for e in edges], dtype=object)
b = np.array([int(x == 0) for x in a], dtype=object)
A = np.array([[int(set(e).isdisjoint(f)) for f in edges] for e in edges], dtype=object)
B = 1-A
C = 4*B-1
degrees = sorted(set(zip(B@a, B@b)))
h = len(degrees)
print("distinct nondegree polynomials (slope, intercept):", degrees)

@lru_cache(None)
def compute(k):
    w = k*a+b
    n = sum(w)
    d = B@w
    mass = w@(A@w)
    D = prod(i*k+j for i,j in degrees)
    H = w*(D//d)
    Q = (C.T*H)@C
    den = 16*D
    cross = w@(A*Q)@w
    sq = w@(Q*Q)@w
    # Degree centering: Y_1 = B diag(w/d) B - (d_i+d_j)/n + w.d/n².
    R = n*n*((B.T*H)@B) - D*(n*(d[:,None]+d[None,:]) - w@d)
    D1 = D*n*n
    c1 = w@(A*R)@w
    s1 = w@(R*R)@w
    gap16 = 16*mass-9*n*n
    fixed = -gap16*den**2 - 32*cross*den - 16*sq
    disc = 16*cross**2-gap16*sq
    centered = -gap16*D1**2 - 32*c1*D1 - 16*s1
    # The seven heavy types induce C5 joined to K2, requiring five colors.
    # Therefore any four-labeling has f >= (8k)^2, even if it splits bags.
    # 8(h_missing-5f) <= 3n²-4mass-32*(8k)^2.
    label = 3*n*n-4*mass-32*(8*k)**2
    vals = (32*mass-21*n*n, label, fixed, cross, disc, centered)
    pars = (n,mass,den,cross,sq,D1,c1,s1)
    return vals,pars

x = sp.symbols("k")
names = ["chi=7 density eligibility", "upper bound on 8(h-5f)",
         "fixed slack", "fixed-center cross", "optimized-scale discriminant",
         "degree-centered slack at t=1"]
# Interpolate integer numerators, not floating spectra. D has degree h;
# fixed Q has degree <= h, and centered R has degree <= h+2.
degree_bounds = [2,2,2*h+2,h+2,2*h+4,2*h+6]
def interpolate(j, bound):
    v = [compute(i)[0][j] for i in range(1,bound+2)]
    y = 0
    fac = 1
    for m in range(bound+1):
        y += v[0]*fac
        v = [t-s for s,t in zip(v,v[1:])]
        fac = fac*(x-(m+1))/sp.Integer(m+1)
    p = sp.Poly(y,x)
    assert all(p.eval(i) == compute(i)[0][j] for i in (bound+2,37,113))
    return p

polys = [interpolate(j,d) for j,d in enumerate(degree_bounds)]
def signed_ranges(p):
    for cutoff in range(1,4001):
        co = p.shift(cutoff).all_coeffs()
        if all(v>=0 for v in co) and co[-1]>0: tail = 1; break
        if all(v<=0 for v in co) and co[-1]<0: tail = -1; break
    else: raise ValueError("tail not certified")
    signs = [int(sp.sign(p.eval(i))) for i in range(1,cutoff)] + [tail]
    return [(i,s) for i,s in enumerate(signs,1) if i==1 or s!=signs[i-2]]
for name,p in zip(names,polys):
    print(name, "degree",p.degree(),"integer sign runs (start,sign)",signed_ranges(p))

# Extract the first obstruction to all scalings of the original witness
# that passes the density screen and cannot be disposed of by any labeling.
k = next(i for i in range(1,4001) if (lambda z:z[0]>0 and z[1]<0 and z[4]<0)(compute(i)[0]))
vals,(n,mass,den,c,sq,D1,c1,s1) = compute(k)
goal = F(9*n*n,16)
raw = F(vals[2],16*den**2)
t0 = max(F(0),F(-c*den,sq))
scaled = goal-mass-2*t0*F(c,den)-t0*t0*F(sq,den**2)
centered = F(vals[5],16*D1**2)
print("first all-scale obstruction k,n,m,delta:",k,n,mass//2,F(mass,n*n))
print("unnormalized fixed slack, optimum t, optimized slack, centered t=1 slack:",
      raw,t0,scaled,centered)
print("all-label upper h-5f:",F(vals[1],8))

# Independent certificate from the paper's definition for this same graph.
w = k*a+b
p = sp.Matrix((A*w).tolist()).charpoly().as_poly()
print("quotient degree and factors:",p.degree(),[(f.as_expr(),m) for f,m in p.factor_list()[1]])
intervals = p.intervals(eps=sp.Rational(1,10**7))
positive = [(l,u,m) for (l,u),m in intervals if l>0]
assert all(l>0 or u<=0 for (l,u),m in intervals)
lo = sum(m*l*l for l,u,m in positive)
hi = sum(m*u*u for l,u,m in positive)
g = sp.Rational(9*n*n,16)
print("positive roots: multiplicity and enclosing interval in millionths",
      [(m,int(sp.floor(10**6*l)),int(sp.ceiling(10**6*u))) for l,u,m in positive])
print("exact integer enclosure of actual D:",sp.floor(g-hi),sp.ceiling(g-lo),
      "extra zero eigenvalues:",n-36)
```
