```python
import sympy as s
from functools import cache
from fractions import Fraction as F
from math import prod

q, m = s.symbols("q m")

@cache
def gauss(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return s.expand(gauss(n-1, k-1) + q**k * gauss(n-1, k))

N = [q**(4-j)*gauss(4,j) - (q-m)*q**(3-j)*gauss(3,j) for j in range(4)]
flags = [1]
for mask in range(1,16):
    J = [j for j in range(4) if mask & (1 << j)]
    flags.append(N[J[0]] * prod(gauss(4-a,b-a) for a,b in zip(J,J[1:])))
def beta(mask):
    return s.expand(sum((-1)**((mask^t).bit_count()) * flags[t]
                        for t in range(16) if mask & t == t))
A, B, C = beta(15), beta(11)+beta(13)+beta(14), beta(10)

# Optimize the exact slab ratio on the integer lattice, not just in the limit.
# For n=m-1 it is (bn+d)^2/[a*n*(cn+e)].
a, b, c = [s.diff(z,m) for z in (A,B,C)]
d, e = [z.subs(m,1) for z in (B,C)]
assert s.expand(A-a*(m-1)) == 0
U = b*e-2*c*d  # derivative has the sign of U*n-d*e
def summary(name, z, q0):
    poly = s.Poly(z,q).shift(q0)
    print(name, "shift", q0, "degree", poly.degree(),
          "constant", poly.TC(), "min coefficient", min(poly.all_coeffs()),
          "negative coefficients", sum(1 for k in poly.all_coeffs() if k < 0))

for name,z in zip(("a","b","c","d","e","U"),(a,b,c,d,e,U)):
    summary(name, z, 2)

def diffnum(n):
    return ((b*(n+1)+d)**2 * n*(c*n+e)
            - (b*n+d)**2 * (n+1)*(c*(n+1)+e))

for parity, n0, q0 in (("even", q/2, 4), ("odd",(q+1)/2,3)):
    summary(parity+" negative left difference", -diffnum(n0-1), q0)
    summary(parity+" positive right difference", diffnum(n0), q0)
    az,bz,cz = [s.Poly(z.subs(m,n0+1),q) for z in (A,B,C)]
    ac = az*cz
    excess = bz*bz-8*ac
    print(parity, "optimal ratio minus 8: leading term",
          excess.LC()/ac.LC(), "* q^", excess.degree()-ac.degree())

# Quantitative dense-restriction extension. Normalize B by F/(q+1),
# F = number of full PG flags. Loss from codimension-one subflags is
# <= (3+p)/(q+1)+(2+3p)/(q^2+q+1), by nonnegativity of all flag h-numbers.
# For k=pq>1 put h=(k-1)^2/k. Cantelli gives unspanned fraction
# delta_j <= 1/(1+q^(j-2)*h). With rank 1 prescribed the loss,
# after multiplying by p, is <= delta_j/q.
# Thus B/(F/(q+1)) >= 1+2p - 1/(1+h) - remainder.
# Bound the remainder for q>=100, k>=2, using h>=1/2.
qq = F(100)
rem = (1/qq + 4/(qq+1) + 5/(qq**2+qq+1)
       + 2*(1+2/qq)*(1/qq+1/qq**2))
print("dense remainder ceiling", rem, "slack to 1/14", F(1,14)-rem)
assert rem < F(1,14)
for lo,hi in ((F(0),F(3,20)),(F(3,20),F(1,5)),(F(1,5),F(1))):
    # lo <= sqrt(p) <= hi; k is also >= 100*lo^2.
    kmin = max(F(2), qq*lo**2)
    t = min(hi, max(lo, F(1,2)))
    margin = 1+2*t*t-2*t
    line_loss = kmin/(kmin*kmin-kmin+1)
    slack = margin-line_loss-F(1,14)
    print("sqrt(p) interval", lo, hi, "k >=", kmin,
          "margin >=", margin, "line loss <=", line_loss, "slack >=", slack)
    assert slack > 0
```
