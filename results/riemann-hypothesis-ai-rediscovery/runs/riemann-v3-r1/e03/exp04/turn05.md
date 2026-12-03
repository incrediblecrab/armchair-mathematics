```python
from fractions import Fraction as F
from math import prod

# Bound the unavoidable Gram deficit from the nonzero zeros of 1-2^(1-s).
# All interval endpoints and the final box test use rational arithmetic.
def atan_range(x, m):
    a = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(m))
    b = a + (-1)**m * x**(2*m+1)/(2*m+1)
    return min(a,b), max(a,b)

al,au = atan_range(F(1,5),16)
bl,bu = atan_range(F(1,239),6)
pl,pu = 16*al-4*bu,16*au-4*bl  # Machin
ll = sum(2*F(1,(2*k+1)*3**(2*k+1)) for k in range(24))
lu = ll + F(3,3**49)
wl,wu = F(90647,10000),F(90648,10000)
assert wl < 2*pl/lu <= 2*pu/ll < wu

def aux_ratio(k):
    t = max(abs(14-k*wl),abs(14-k*wu))
    return t*t/(1+t*t)

E = F(7870943597071479124566411877,19807040628566084398385987584)
for m in [2,3,4,5,6,8,12,16,24,32]:
    prod_bound = prod(aux_ratio(k) for k in range(-m,m+1) if k)
    effective = 1-(1-E)/prod_bound
    print(m,"auxiliary deficit >=",float(1-prod_bound),
          "remaining single-node deficit <=",float(effective),
          "excludes 3/5 box:", effective < F(20,61))
    if effective < F(20,61):
        print("outward 10^-8 bounds:",
              (10**8*(1-prod_bound))//1, -((-10**8*effective)//1))
        break

# For 3/5 <= sigma <= 1, |gamma-14| <= 1/2, the node deficit
# (2*sigma-1)/(sigma^2+(gamma-14)^2) is at least 20/61:
# 61*(2*sigma-1)-20*(sigma^2+1/4)=(5*sigma-3)*(22-4*sigma).
def ratio(a,z,x,y):
    return ((x-z)**2+y*y)/((x+z-2*a)**2+y*y)
assert 1-ratio(F(1,2),1,F(3,4),1)**2 == F(336,625)
assert 1-prod(ratio(F(1,4),F(1,2),x,1) for x in [F(2,3),F(1,3)]) == F(711,2080)

# Uniform Gram error: for N even and n odd >= N, the centered
# alternating square wave in t=1/x has primitives on [n,t] bounded
# in magnitude by 1/(2*q). Integration by parts with t^-2 gives
# <= n^-2/(2*q) per interval. Sum n>N via integral comparison.
# Truncated branch: N >= D/(2*q^(3/2)). Large-q branch: sum ALL
# n>=1 of n^-2 <=2 and q^(3/2)>=D. Round grid breakpoints left:
# N+m1+2 jumps costing at most 1/S each. Include log/root/final floor.
D,S = 2**19,2**46
eps = F(1,D)+F(2*D+6,S)
assert eps < F(1,2**18)
print("uniform Gram error bound",eps)
```
