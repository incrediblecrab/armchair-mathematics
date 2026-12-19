```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter

# x,y are offsets from 2t,t. Here x=1 means >=2t+1;
# y=-1 means <=t-1. Only cross-pairs D x R are used.
cells = list(product((-1,0,1), (0,1), (0,1), (0,1), (-1,0,1)))
def flags(u):
    x,a,j,b,y = u
    return x >= 0 and y+j+b <= 1, x+a+j >= 1 and y <= 0

D = [u for u in cells if flags(u) == (False,True)]
R = [u for u in cells if flags(u) == (True,False)]
def conflict(u,v):
    x,a,j,b,y = u
    X,A,J,B,Y = v
    return (x+X+a*A+j*J+b*B < 0 or
            -y-Y+(1-a)*(1-A)+(1-j)*(1-J)+(1-b)*(1-B) < 0)

# In units of C(3t,t)^2, each vertex weighs AZ, A, 1, or Z,
# with A=2t/(t+1) and Z=sum_{j<t} C(3t,j)/C(3t,t).
monomials = [(1,1),(1,0),(0,0),(0,1)]
def kind(u):
    x,_,_,_,y = u
    return monomials.index((int(x==-1)+int(y==1),int(x==1)+int(y==-1)))

rows = Counter()
for mask in range(1<<len(D)):
    selected = [u for j,u in enumerate(D) if mask>>j & 1]
    neighbors = [v for v in R if any(conflict(u,v) for u in selected)]
    coeff = [0]*4
    for u in selected: coeff[kind(u)] -= 1
    for v in neighbors: coeff[kind(v)] += 1
    rows[tuple(coeff)] += 1
print("donors, recipients, edges, Hall subsets, distinct Hall polynomials:",
      len(D),len(R),sum(conflict(u,v) for u,v in product(D,R)),sum(rows.values()),len(rows))

# 1-4/t <= Z <= 1: the kth term of Z is at most 2^-k and
# at least 2^-k(1-(3k^2-k)/(4t)). For k<=t this follows from
# prod(1-d_j)>=1-sum(d_j), d_j=(3j+1)/(2t+j+1), j=0,...,k-1.
# For k>t the proposed lower bound is nonpositive. Summing uses
# sum k/2^k=2 and sum k^2/2^k=6.
def shifted_coeffs(c,K,T):
    # At Z=1-K/t, multiply Hall slack by t(t+1), then set t=T+s.
    az,a,one,z = c
    h = 2*az+2*a+one+z
    b = -2*K*az+one+(1-K)*z
    d = -K*z
    return (h,2*T*h+b,T*T*h+T*b+d)

for T in (4,8,16,32,64,128,512):
    failed = [(c,K) for c in rows for K in (0,4)
              if min(shifted_coeffs(c,K,T)) < 0]
    print("symbolic threshold",T,"failed endpoint polynomials",len(failed),
          "examples",failed[:5])
    if not failed:
        break
if not failed:
    bad = []
    for t in range(1,T):
        A = Fraction(2*t,t+1)
        Z = Fraction(sum(comb(3*t,j) for j in range(t)), comb(3*t,t))
        for c in rows:
            if sum(v*w for v,w in zip(c,(A*Z,A,1,Z))) < 0:
                bad.append((t,c))
    print("finite exceptions below symbolic threshold:",bad)
else:
    for c,K in failed:
        print("unresolved",c,"K",K,"coeffs",shifted_coeffs(c,K,T))
print("corner diagnostics:",
      [(a,z,sum(n for (az,aa,o,zz),n in rows.items()
                if az*a*z + aa*a + o + zz*z < 0))
       for a,z in product((1,2),(0,1))])
```
