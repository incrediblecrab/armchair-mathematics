```python
from fractions import Fraction as F
import sympy as sp
import networkx as nx
from collections import Counter

# Simplify the uniform proof: no large-degree cutoff, anchor polynomial,
# or enumeration of root degrees is needed. A single growth sequence suffices.
# l=0,1 follow directly from Yang--Lu (h=1 separately), so take integer l>=2.
#
# In a minimum-order violation every vertex off a protected height geodesic
# has degree >=5 by weak deletion. In particular s <= (k-1)/sqrt(5)+1/sqrt(2)
# < s0=(k-1)/2+1/sqrt(2). The root correction is >= (s-s0)/sqrt(k+l).
# Verify the identity giving this last estimate, using the ratio z=q/p.
z,k,s,t = sp.symbols("z k s t", positive=True)
ell = (k*z**2-1)/(1-z**2)
assert sp.factor(ell+s-(ell+t)/z -
                 (s-k+(k-1)/(1+z)+(1-t)/z)) == 0

# The x-deleted reflection suffices if 1-2u^2 >= L*u*(e-2u),
# u=s/k, e=2s0/k, L=2*M2/sqrt(k+l), with e-2u>0.
# It suffices that this quadratic have nonpositive discriminant after
# increasing both L and e. Force M2^2 >= (9/2)(k+2) in ALL cases.
def disc(L,e):
    return 8*(L-1)-(L*e)**2

# k=2: M2^2 <=17 would certify; the forced integer degree is >=18.
assert F(33,8)**2 >= 17
assert (1+2*(F(121,100)-1))**2 >= 2
assert disc(F(33,8), F(121,100)) > 0
# k>=3: M2^2 <= (9/2)(k+2) would give L <= sqrt(18) < 17/4.
assert F(17,4)**2 >= 18
assert (1+3*(F(8,7)-1))**2 >= 2
assert disc(F(17,4), F(8,7)) > 0
print("initial reflection discriminant margins:",
      disc(F(33,8),F(121,100)),disc(F(17,4),F(8,7)))

# Put v=sqrt((k+2)/4)>=1, so k=4v^2-2. At distance <=2 the forced
# degree is >=18 v^2. T_k=sqrt(k)+(sqrt(2)-1)/sqrt(k).
# Since sqrt(k) <= sqrt(2)*(2v-1), T_k <= T_2+2sqrt(2)*(v-1).
# Therefore j+1+T_k <= v*(j+1+7/4) whenever j>=2.
v = sp.symbols("v",positive=True)
assert sp.factor(2*(2*v-1)**2-(4*v**2-2)) == 4*(v-1)**2
assert 1+1/sp.sqrt(2) < F(7,4) and 2*sp.sqrt(2)<3

# At distance <=j let degree D>=v^2 d. Full-ball reflection and the
# neighbor charge imply that failure forces maximum neighbor-two-ball
# sqrt(degree) > (D/(j+1+T_k)-1)/(a+b/D)
# >= v*(d/(j+1+7/4)-1)/(a+b/d).
a,b = F(9,20), F(11,10)
assert 1/sp.sqrt(5)<a and 1+sp.sqrt(2)-3*a<b
chain = [(2,18),(4,29),(6,45),(8,76),(10,169)]
for (j,d),(j2,d2) in zip(chain,chain[1:]):
    m = (d/(j+1+F(7,4))-1)/(a+b/d)
    assert j2==j+2 and m>0 and m*m>d2
    print(f"growth ({j},{d}) -> ({j2},{d2}), exact squared margin:",m*m-d2)

# Forever after, d=(j+3)^2 works: a+b/d<=1/2 and j+1+7/4<j+3
# force the next normalized sqrt(degree) > 2(j+2) >= j+5.
assert chain[-1]==(10,(10+3)**2) and a+b/F(169)<=F(1,2)
print("induction: at distance <=j, degree >= ((k+2)/4)*(j+3)^2 for every even j>=10; impossible in a finite cap")

# Definition-level example with two cyclic sides and actual b distinct
# from l: C4 and C4 sharing only 0; replace the second by 0-4-5.
def idx(g):
    counts=Counter(tuple(sorted((g.degree(u),g.degree(v)))) for u,v in g.edges())
    return dict(counts),sp.simplify(sum(n/sp.sqrt(a*b) for (a,b),n in counts.items()))
g=nx.cycle_graph(4)
p=g.copy()
nx.add_cycle(g,[0,4,5,6])
nx.add_path(p,[0,4,5])
for label,H in [("original",g),("pruned",p)]:
    counts,R=idx(H)
    print(label,"degree pairs:",counts,"eccentricities:",nx.eccentricity(H),
          "R:",R,"R-radius:",sp.simplify(R-nx.radius(H)))
assert nx.radius(g)==nx.radius(p)==2 and idx(g)[1]>idx(p)[1]
```
