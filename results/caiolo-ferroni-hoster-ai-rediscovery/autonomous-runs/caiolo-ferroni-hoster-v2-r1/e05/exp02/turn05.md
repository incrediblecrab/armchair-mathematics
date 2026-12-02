```python
import sympy as s
from functools import cache
from math import prod
q, n, z = s.symbols("q n z")
@cache
def gb(a,b):
    if not 0<=b<=a: return 0
    if not b: return 1
    return s.expand(gb(a-1,b-1)+q**b*gb(a-1,b))
def ranks(m): return [r for r in range(1,5) if m&(1<<(r-1))]
def above(r,m):
    rs=ranks(m)
    return prod(gb(5-a,b-a) for a,b in zip([r]+rs,rs))
def h(i,j): return (-1)**((i^j).bit_count()) if i&j==j else 0
w=[s.expand((q-1)*sum(h(i,j) for i in (11,13,14))-2*h(15,j)-(q-1)**2*h(10,j)) for j in range(16)]
slope=s.factor(sum(w[j]*above(0,j) for j in range(1,16,2))/gb(5,1))
T=gb(3,1)
Ns=gb(5,3)
through=gb(4,2)
g1=q*(q**2+1)    # gain, over empty trace, for a singleton ambient line
g2=q**2*(q+1)     # gain for a spanned ambient line
# Allocate each line gain equally to its T incident planes.
# The residual plane loss (relative to the empty restriction) for
# collinear trace of size z>=2 is exactly the affine function M(z).
M=s.factor(q*(q+1)+q*(q-1)*z-(g2+q*z*g1)/T)
print("slope per point",slope,"M(z)",s.collect(s.expand(M*T),z),"/",T)
assert s.factor(M-(q*(q+1)-(g2+z*q*(q+1))/T))==0

# For trace size 0,1, and rank 3, bound the residual by the SAME M(z).
# A noncollinear triple meets at least 3q ambient lines, each receiving
# gain >=g1. M decreases with z; z<=T. For q>=3 this bound suffices.
for desc,diff in [
    ("empty", M.subs(z,0)),
    ("singleton", M.subs(z,1)-(q*(q+1)-(q+1)*g1/T)),
    ("spanning", M.subs(z,T)-(2*q**2-3*q*g1/T))]:
    print("plane slack",desc,s.factor(diff))

# Every ambient hyperplane makes a nonnegative gain over empty trace:
# in the only nontrivial case, rank-3 trace in a plane, the loss equals
# (q-1)(q-z+sum_L(|L|-q)) <= q(q-1), since the number of full lines
# is <=z by incidence counting. The empty-trace loss is q(q+1).
# Summing M(z) uses only sum_planes z = n*[4 choose 2]_q.
Dlo=s.factor(w[0]+n*slope-Ns*M.subs(z,0)-n*through*s.diff(M,z))
H=gb(4,1)
Nth=s.factor(s.solve(Dlo,n)[0])
print("D lower bound",s.collect(s.expand(Dlo*T),n),"/",T)
print("excess of n threshold over the size of one hyperplane:",
      s.factor(Nth-H), "polynomial part",s.div(*s.fraction(s.factor(Nth-H)),q)[0])
for j in range(0,8):
    slack=s.factor(Dlo.subs(n,H+q+j))
    num,den=s.fraction(slack)
    if min(s.Poly(num,q).shift(3).all_coeffs())>=0:
        print("D >=0 at H+q+",j,"slack",slack)
        break

# Exploit exact second moments: strengthen the plane majorant to
# M(z)-c*(z-2)*(z-q-1), which is still a majorant on collinear
# traces 2<=z<=q+1. Candidate c=1/q, 1, (q-1), etc., limited by
# spanning traces. For z>=q+2 the number of met lines is >=
# z*T? Instead use second-moment Cauchy: met lines >= z*(q+1)^2/(q+z).
# The residual is <=2q^2 - g1/T * that count.
for c in [1/q, (q-1)/q, s.Integer(1)]:
    U=M-c*(z-2)*(z-q-1)
    slack=s.factor(U-2*q**2+(g1/T)*z*(q+1)**2/(q+z))
    print("quadratic maj",c,"slack at full plane",s.factor(slack.subs(z,T)),
          "singleton slack",s.factor(U.subs(z,1)-q*(q+1)+(q+1)*g1/T))
```
