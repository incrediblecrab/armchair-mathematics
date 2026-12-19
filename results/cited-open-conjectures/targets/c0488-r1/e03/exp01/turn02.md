```python
import sympy as S
from itertools import combinations_with_replacement
from collections import Counter

# Sharpness control on the same cover, one degree beyond the cutoff.
# Write x2=beta*y, w=gamma*v, beta^3=-5, gamma^3=beta.
s,t,y,z,v = V = S.symbols("s t y z v")
C = [5*y**3-3*s**3-2*t**3, z**3-2*s**3-t**3, v**3-s*t*y]
q = (t-s)*(t-2*s)
f = (t-2*s)*(y**2+s*y+s**2)
W = C + [q*l for l in V] + [f]
cubics = [S.prod(a) for a in combinations_with_replacement(V,3)]
mat = S.Matrix([[S.Poly(g,*V).coeff_monomial(m) for m in cubics] for g in W])
print("dimension of explicit cubic space:", mat.rank())

# In E={5y^3=3s^3+2t^3}, let P=[1:1:1]. For rho:C->E take
# A=rho^*(H_E+P). Both cubic root extensions have eigensheaves
# O_E, O_E(-H_E), O_E(-2H_E) before taking their tensor product.
# On E all nine summand degrees below are nonzero, so h0=max(degree,0).
h = [[max(4-3*(i+j),0) for i in range(3)] for j in range(3)]
print("degree A, eigenspace dimensions, h0:", 9*4, h, sum(map(sum,h)))

# On s=1, q is among the generators, so there are exactly two t-fibers.
# At infinity t*q=t^3 forces t=0, then C forces y=z=v=0.
aff = lambda g: g.subs(s,1)
total = 0
for a in (1,2):
    sub = {s:1,t:a}
    Y = S.gcd(S.Poly(C[0].subs(sub),y,domain=S.QQ),
              S.Poly(f.subs(sub),y,domain=S.QQ)).monic()
    Z = S.Poly(C[1].subs(sub),z,domain=S.QQ)
    norm = S.resultant(Y.as_expr(),a*y,y)
    assert Y.gcd(Y.diff()).degree() == Z.gcd(Z.diff()).degree() == 0
    assert norm != 0  # v^3=a*y has three distinct roots above each y
    points = Y.degree()*Z.degree()*3
    total += points
    print("t, y-polynomial, z-polynomial, norm(a*y), reduced points:",
          a,Y.as_expr(),Z.as_expr(),norm,points)
print("total reduced points:",total)

# Independently compute the restriction rank of *all* cubics on these
# points; projective normality identifies the residual h0 on C.
G = S.groebner([aff(g) for g in W],v,z,y,t,order='lex',domain=S.QQ)
rem = [S.Poly(G.reduce(aff(m))[1],v,z,y,t) for m in cubics]
cols = sorted(set.union(*(set(p.monoms()) for p in rem)))
rank = S.Matrix([[p.coeff_monomial(b) for b in cols] for p in rem]).rank()
print("evaluation rank, cubic kernel, h0(3H-Z) on C:",
      rank,len(cubics)-rank,len(cubics)-rank-len(C))
assert (mat.rank(),total,rank)==(9,45,26)
```
