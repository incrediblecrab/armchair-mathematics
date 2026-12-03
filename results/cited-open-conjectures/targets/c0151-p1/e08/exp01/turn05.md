```python
from itertools import product
from fractions import Fraction as F
from math import comb
import networkx as nx
import numpy as np
import sympy as sp

codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
from itertools import combinations
wheel = nx.wheel_graph(6)
counts = []
for code in codes:
    G = nx.from_graph6_bytes(code.encode())
    counts.append(sum(nx.is_isomorphic(G.subgraph(S),wheel) for S in combinations(range(10),6)))
print("induced hub-plus-C5 supports, in core order:", counts)

# Base wheel blow-up in units of t: the hub has weight 3, each rim cell 1.
# Count the walks of the actual 8-vertex base, not of its unweighted core.
A = np.zeros((8,8), dtype=np.int64)
A[:3,3:] = A[3:,:3] = 1
for i in range(5):
    A[3+i,3+(i+1)%5] = A[3+(i+1)%5,3+i] = 1
assert all(A.sum(1)==5)
P = [np.linalg.matrix_power(A,k) for k in range(7)]
T = [int(X.trace()) for X in P]
types = []
for h in product(range(2),repeat=6):
    if h[0] and any(h[1+i] and h[1+(i+1)%5] for i in range(5)): continue
    b = np.array([h[0]]*3+list(h[1:]),dtype=np.int64)
    d = int(b.sum())
    # coefficient of the weight of an extra cell in raw tr(A^k):
    # k choices of its unique position, with both endpoints in its neighborhood.
    linear = tuple(k*int(b@P[k-2]@b) for k in range(2,7))
    types.append((d,linear))
types = sorted(set(types))
assert max(d for d,_ in types)==5
print("base moments k=2..6",T[2:],"different moment types",len(types))

# z is the total extra weight in units of t. All ten cells, even the six
# wheel cells, may receive extra weight. In walks with j>=2 extra positions,
# assign those positions first: each remaining base position has <=5 choices
# following its predecessor, dropping the closing constraints of the runs.
# The resulting tail bound is sum binom(k,j)*5^(k-j)*z^j.
# A Rayleigh vector 1 on the base, d/5 on each extra vertex gives, with
# H=sum_i (d_i/5)^2 z_i, rho_raw >= (40+10H)/(8+H) >= 5+5H/(8+z).
# The tangent for rho_raw^k is 5^k[1+kH/(8+z)]. Combining these linear
# terms before maximizing over neighborhood types preserves their correlation.
def upper_float(z,u,v):
    n=8+z
    co=[1,2*u,u*u+2*v,2*u*v,v*v]
    base = sum(c*(T[k]-(5**k if k>2 else 0)+sum(comb(k,j)*5**(k-j)*z**j for j in range(2,k+1)))/n**k
               for k,c in zip(range(2,7),co))
    return base+z*max(sum(c*(l[k-2]-(k*5**(k-2)*d*d/n if k>2 else 0))/n**k
                      for k,c in zip(range(2,7),co)) for d,l in types)

from scipy.optimize import minimize
lo,hi=0.,1.
for _ in range(28):
    mid=(lo+hi)/2
    res=minimize(lambda x:upper_float(mid,*x),[3.5,1.],
                 method="Nelder-Mead",bounds=[(0,20),(0,40)],
                 options={"maxiter":200,"xatol":1e-8,"fatol":1e-12})
    if res.fun<=4/9: lo=mid
    else: hi=mid
res=minimize(lambda x:upper_float(lo,*x),[3.5,1.],method="Nelder-Mead",
             bounds=[(0,20),(0,40)],options={"maxiter":500,"fatol":1e-13})
u,v=(F(float(x)).limit_denominator(100) for x in res.x)
print("trial maximum z",lo,"fixed u,v",u,v)

# Exact positivity on [0,L] by the degree-seven Bernstein coefficients.
z=sp.symbols('z')
N=8+z
co=[1,2*u,u*u+2*v,2*u*v,v*v]
common=sp.Rational(4,9)*N**7-sum(c*N**(7-k)*(T[k]-(5**k if k>2 else 0)
          +sum(comb(k,j)*5**(k-j)*z**j for j in range(2,k+1)))
          for k,c in zip(range(2,7),co))
polys=[]
for d,l in types:
    p=common-z*sum(c*(N**(7-k)*l[k-2]-(N**(6-k)*k*5**(k-2)*d*d if k>2 else 0))
                   for k,c in zip(range(2,7),co))
    Pz=sp.Poly(p,z)
    polys.append([F(Pz.nth(i)) for i in range(8)])
def minbern(polys,L):
    return min(sum(p[j]*L**j*F(comb(i,j),comb(len(p)-1,j)) for j in range(i+1))
               for p in polys for i in range(len(p)))
L=F(int(lo*1000),1000)
while minbern(polys,L)<=0:
    L-=F(1,1000)
b=minbern(polys,L)
print("exact passing cone z<=",L,"min Bernstein coefficient",b,
      "uniform gap 4/9-U >=",b/(8+L)**7)

# On the inner cone, ALL deletion certificates fail, not merely one cut.
# A deletion to a three-colorable remainder must erase a whole base wheel
# cell, losing >=5t^2 edges. An independent deletion loses <=15t^2 base
# edges and at most 5z+z^2/2 other edges (units of t^2).
# The normalized J/(4n^2) upper bound below is convex in deleted edge mass.
def deletion_upper(q):
    n=8+q
    a,b=F(5),15+5*q+q*q/2
    D=4*n*n-240-6*a
    J=max(4*n*n-240-6*e+F(81,256)*e*e for e in (a,b))
    return D,J
Ld=F(0)
for i in range(1,int(L*1000)+1):
    q=F(i,1000)
    if max(deletion_upper(q))<0: Ld=q
print("simultaneously certified deletion-failure cone z<=",Ld,
      "D/t² and J/(4n²t²) strictly negative upper bounds",deletion_upper(Ld))
```
