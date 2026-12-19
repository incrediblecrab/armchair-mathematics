```python
from math import isqrt
from fractions import Fraction as F
import sympy as sp

# A uniform spectral certificate, not a shape sweep:
# C = adjacency of missing cross pairs on the original vertices, D = diag(C1).
# ZZ^t <= D+C because every subdivided pair is missing and contributes
# (e_i+e_j)(e_i+e_j)^t. On 1-perp, A0+I has quadratic form -C.
# At x >= 2 the Schur form A0+I+ZZ^t/x is therefore <= (D-C)/2,
# whose top eigenvalue is <= (k+sqrt(k^2-e))/2 <= k-e/(4k).
# Here e=ab-m is the number of direct cross edges. For k>=4 take
# x=k-1-e/(4k)>=2, proving lambda2+1 <= k-e/(4k).
# At x=k-1>=1 the simpler bound -C+ZZ^t/x <= D proves lambda2+1 <= k.

# For k>=5 bound the original Randic deficit D0=k-R0.
# Each same-clique mixed-degree term in 2D0/(ab) is bounded by
# d/b*(1/sqrt(d)-1/sqrt(h))^2 = (w-1)/(h*(w+1)), w=sqrt(h/d).
w, d = sp.symbols("w d", positive=True)
h = d*w**2
assert sp.cancel(d/(h-d)*(1/sp.sqrt(d)-1/(w*sp.sqrt(d)))**2
                 - (w-1)/(h*(w+1))) == 0
assert F(2*5-1,5-1) == F(3,2)**2  # h/d <= 2+1/(k-1)
assert (F(3,2)-1)/(F(3,2)+1) == F(1,5)
# h,j >= k, so each such term is <= 1/(5k). The cross term is
# <= (1-1/sqrt(2))^2/k = (3/2-sqrt(2))/k < 1/(10k).
assert (F(3,2)-F(1,10))**2 < 2
assert (2*F(1,5)+F(1,10))/2 == F(1,4)
# Hence D0 < ab/(4k); gain per subdivision >= 1/sqrt(k)-1/k > 1/(4k).
assert F(5,4)**2 < 2
print("k>=5: R-(lambda2+1) > m*(1/sqrt(k)-5/(4k)) > 0")

# Only k=2,3,4 remain. The spectral bound lambda2+1<=k is enough.
# Certify R(k,a,b,1)>k; the positive gain then covers every m and shape.
S = 1 << 64
def interval(k,a,b):
    d,h,j = k-1,k-1+b,k-1+a
    terms = [(a*b-1,h*j),(1,2*h),(1,2*j)]
    for v,z in ((a,h),(b,j)):
        u=k-v
        terms += [(v*(v-1)//2,z*z),(u*(u-1)//2,d*d),(u*v,z*d)]
    L=U=-k*S
    for n,z in terms:
        t=isqrt(S*S//z)
        L+=n*t
        U+=n*(t+(z*t*t!=S*S))
    return L,U

for k in (2,3,4):
    rows = sorted((*interval(k,a,b),a,b)
                  for a in range(1,k+1) for b in range(a,k+1))
    L,U,a,b=rows[0]
    assert U < rows[1][0] and 4*L>S
    print("k, cuts, minimizing (a,b), exact bracket for min(R(m=1)-k):",
          k,len(rows),(a,b),(1000*L//S,-(-1000*U//S)),"/1000")
```

