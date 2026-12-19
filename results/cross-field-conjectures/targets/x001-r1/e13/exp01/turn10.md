```python
from itertools import product
from fractions import Fraction as F
import numpy as np
import sympy as sp

# Can the seed need a different obstruction from the denominator-9 vertex?
# Work with cycle increments k, prescribed shifts h, residue r=(k-h)%3.
h=(0,0,1,0)
def translated_atom(inc):
    assert sum(inc)%3==0
    # Uniformly translate all four outcomes of this deterministic cycle.
    return [[F(int(k==a)) for k in range(3)] for a in inc]
seed=[[F(1+4*(k==a),7) for k in range(3)] for a in h]
corner=[[F((2,1,0)[(k-a)%3],3) for k in range(3)] for a in h]
joint=[translated_atom(tuple((a+2*(e==bad))%3 for e,a in enumerate(h)))
       for bad in range(4)]
assert all(seed[e][k]==F(3,7)*corner[e][k]+sum(t[e][k] for t in joint)/7
           for e,k in product(range(4),range(3)))
cost=lambda q:sum(q[e][k]*((k-h[e])%3)
                  for e,k in product(range(4),range(3)))
print("Seed decomposition: corner weight 3/7, four joint weights 1/7 each.")
print("Residue costs seed, corner, joint:",cost(seed),cost(corner),
      [cost(t) for t in joint])
print("Sharp minimum nonjoint weight from the residue inequality:",
      (2-cost(seed))/(2-cost(corner)))

# All-ranks test which DOES NOT require any settings to coincide, or any
# symmetry of the vectors. With raw N/d=M, row/col absolute sums r,c,
# K=diag(r)^(-1/2) N diag(c)^(-1/2). Test sigma_max(K)^2 = 1/2.
# This would give ||U.T M V||_* <= sqrt(2) even in arbitrarily high
# dimension, by Schatten Holder. Collapsed optimal CHSH attains this.
edges=[(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def oriented(tables):
    N=sp.zeros(6)
    for e,(a,b,o) in enumerate(edges):
        T=sp.Matrix(3,3,tables[e])
        N[3*a:3*a+3,3*b:3*b+3]=(-1)**(a*b)*(T if o==1 else T.T)
    return N,2*sum(tables[0])
def cyclic(q):
    return oriented([[q[3*e+(j-i)%3] for i,j in product(range(3),repeat=2)]
                     for e in range(4)])
cases=[
    ("seed",cyclic(tuple(int(7*v) for row in seed for v in row))),
    ("denominator 6",cyclic((0,0,2,0,1,1,0,1,1,0,1,1))),
    ("denominator 9",cyclic((0,1,2)*4)),
    ("denominator 5",oriented([[0,0,1,1,0,1,0,2,0],
                              [0,0,1,1,0,1,1,1,0],
                              [0,1,1,1,0,0,1,1,0],
                              [0,1,1,1,0,1,0,1,0]]))]
z=sp.symbols("z")
for name,(N,d) in cases:
    C=N.applyfunc(abs)
    r=C*sp.ones(6,1); c=C.T*sp.ones(6,1)
    assert sum(r)==sum(c)==2*d
    R=sp.diag(*r); S=sp.diag(*c)
    B=N*S.inv()*N.T
    poly=(R.inv()*B).charpoly(z).as_expr()
    Q=sp.Poly(sp.cancel(poly/(z-sp.Rational(1,2))**2),z)
    # The two group-constant modes have squared singular value 1/2.
    # Remove these and isolate the spectrum on the centered modes.
    mu=max(iv[1] for iv,mult in Q.intervals(eps=sp.Rational(1,10**9)))
    eta=sp.ceiling(1000*mu)/1000
    # A convenient rational upper bound on the centered spectrum.
    G=sp.zeros(6)
    for a in (0,3):
        g=r[a:a+3,:]
        G[a:a+3,a:a+3]=g*g.T/sum(g)
    gap=sp.Rational(1,2)*G+eta*(R-G)-B
    # All principal minors, not just leading ones, for PSD.
    from itertools import combinations
    assert all(gap.extract(I,I).det()>=0
               for k in range(1,7) for I in combinations(range(6),k))
    print(name,"centered squared-singular polynomial:",sp.factor(Q.as_expr()),
          "certified centered norm^2 <=",eta,"global norm^2 = 1/2:",eta<=sp.Rational(1,2))
    # In particular for arbitrary Alice rows and entirely unrestricted Bob:
    # ||H||_F^2 <= lambda_max(2 F0 + 4 eta (F-F0)), where
    # F=U.T R U/(2d), F0=U.T G U/(2d). Check the transposed bound too.
    rb=c
    Gb=sp.zeros(6)
    for a in (0,3):
        g=rb[a:a+3,:]
        Gb[a:a+3,a:a+3]=g*g.T/sum(g)
    gapB=sp.Rational(1,2)*Gb+eta*(S-Gb)-N.T*R.inv()*N
    assert all(gapB.extract(I,I).det()>=0
               for k in range(1,7) for I in combinations(range(6),k))

# Exact Frobenius score at the split configuration which exposed the
# denominator-9 vertex over ALL joint boxes in turn 5. Check that the
# projected score there really is the norm, not merely a lower bound.
N,d=cases[2][1]
def circle(angle):
    return [sp.cos(angle),sp.sin(angle)]
U=sp.Matrix([circle(t+2*sp.pi*i/3) for t in (0,3*sp.pi/2) for i in range(3)])
V=sp.Matrix([circle(t+2*sp.pi*i/3) for t in (3*sp.pi/4,5*sp.pi/4) for i in range(3)])
H=(U.T*N*V/d).applyfunc(sp.simplify)
sq=sp.simplify(sum(x*x for x in H))
assert sq==(2+sp.sqrt(3))/6
print("Trine split d9: exact H =",H,"Frobenius squared =",sq,
      "classical squared = 1")
```
