```python
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement
import sympy as sp

# Replace the exhaustive 11-vertex partition search with size-only bounds.
# H = complement of G is C3 + C3 + C5, hence is 2-regular.
# For the unit Perron vector v of B (the complete multipartite graph),
# v' A v = (sum v)^2 - 3 + sum_{ij in E(H)} (v_i-v_j)^2.
# Also (sum v)^2 = rho/(1-sum a_i^2).
def lower(s):
    if len(s)==1: return Q(88)
    l,r=Q(0),Q(11)
    for _ in range(60):
        m=(l+r)/2
        if sum(Q(p)/(p+m) for p in s)>1: l=m
        else: r=m
    den_hi=1-sum((Q(p)/(p+r))**2 for p in s)
    TB=121-sum(p*p for p in s)
    # chi(G)=5, and H has at most p edges on any p vertices.
    I=max(5-len(s),sum(max(0,comb(p,2)-p) for p in s))
    return TB-88-r*r+4*I+2*l*l/den_hi-6*r

sizes=[s for k in range(1,5) for s in combinations_with_replacement(range(1,12),k)
       if sum(s)==11]
for group in [sorted(sizes,key=lower)[:6]]:
    print("smallest size-only lower bounds, rounded DOWN to hundredths:",
          [(s, int(100*lower(s)) , "hundredths") for s in group])
print("size types:", len(sizes))
print("all nonbalanced types above 70:",
      all(lower(s)>70 for s in sizes if s!=(2,3,3,3)))

# For (2,3,3,3), I>=1 and the 2-set has >=2 edges to its outside
# in H. Both are attained (color the cycle alternating except one edge).
# Evaluate the attained correction directly.
r=3+3*sp.sqrt(3)
a,b=3/(3+r),2/(2+r)
den=1-3*a*a-b*b
best=sp.simplify(r*r+6+4*(1-a)**2/den-8*(1-a)*(1-b)/den)
print("balanced minimum:",best, "target:",Q(1089,16))
print("true positive energy:",sp.simplify(64+2*((sp.sqrt(5)-1)/2)**2))
```
