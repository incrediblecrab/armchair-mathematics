```python
import sympy as s
from functools import cache
from math import prod

q, n = s.symbols("q n")  # n=m-1
@cache
def g(i,j):
    if not 0 <= j <= i: return 0
    if not j: return 1
    return s.expand(g(i-1,j-1)+q**j*g(i-1,j))

N = [q**(4-j)*g(4,j)-(q-1-n)*q**(3-j)*g(3,j) for j in range(4)]
f = [1]
for t in range(1,16):
    J = [j for j in range(4) if (t>>j)&1]
    f.append(N[J[0]]*prod(g(4-i,j-i) for i,j in zip(J,J[1:])))
def beta(i):
    return s.expand(sum((-1)**((i^j).bit_count())*f[j]
                        for j in range(16) if i&j==j))
A,B,C = beta(15),beta(11)+beta(13)+beta(14),beta(10)
a,b,c = (s.diff(z,n) for z in (A,B,C))
d,e = (z.subs(n,0) for z in (B,C))
assert s.expand(A-n*(q**2-1)*(q**3-1)*(q**4-1))==0

# Minimizing over positive REAL n yields a lower bound for both parities.
# The difference from this relaxed minimum has an exact square numerator.
U = b*e-2*c*d
assert s.expand(e**2*B**2-4*d*(b*e-c*d)*n*C-(U*n-d*e)**2)==0
num, den = 4*d*(b*e-c*d), a*e**2
gap = s.Poly(q*num-(8*q+12)*den,q)
shift = gap.shift(2)
print("continuous minimum exceeds 8+12/q: degree, constant and minimum",
      "of q=2+u coefficients:", shift.degree(), shift.TC(), min(shift.all_coeffs()))
print("second-order coefficient of relaxed minimum:",
      gap.LC()/s.Poly(den,q).LC(), "excess power",
      gap.degree()-1-s.degree(den,q))
assert min(shift.all_coeffs())>0

for name,n0 in (("even",q/2),("odd",(q+1)/2)):
    a0,b0,c0 = (z.subs(n,n0) for z in (A,B,C))
    den0 = s.Poly(q*a0*c0,q)
    gap0 = s.Poly(q*b0**2-(8*q+12)*a0*c0,q)
    print(name, "minimizer m =", n0+1, "next ratio term:",
          gap0.LC()/den0.LC(), "* q^",gap0.degree()-den0.degree())
for desc,z in (("constant term of slab D/(q(q-1)) at m=2",
                ((q-1)*B-2*A-(q-1)**2*C).subs(n,1)),
               ("slope of slab D/(q(q-1)) in m",
                s.diff((q-1)*B-2*A-(q-1)**2*C,n))):
    print(desc, s.cancel(z/(q*(q-1))))
```
