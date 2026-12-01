```python
from math import comb
from fractions import Fraction
import sympy as S

# W H* = Z(-x). For a paving lattice of rank r=m+1 the bottom row
# of W^(-1) below rank m is Boolean. Write V_m(k) for its entry at
# the top of U(m,k). Since (-x)^d-W_d=W_{d-1} for d>0, the top
# entry of H* is sum_H V_m(|H|)-V_m(n).
#
# Check V_m(k)'s proposed permutation expansion as a polynomial in
# BOTH k and x: degrees at most m-1 and m, respectively.
RMAX = 40
allp = [[1]]
up = [[1]]  # stable-descent permutations with no first descent
euler = [1]  # A_1(x)
grid = 0

for m in range(1, RMAX):
    r = m+1
    euler = [(j+1)*(euler[j] if j < m else 0)
             + (r-j)*(euler[j-1] if j else 0) for j in range(r)]
    weights = [[comb(k-1-i, m-1-i) for i in range(m)]
               for k in range(m, 2*m)]
    for z in range(m+1):
        W = [(-1)**d * sum(z**j for j in range(d+1)) for d in range(m+1)]
        F = [1]
        for d in range(1, m):
            F.append(-sum(comb(d,j)*F[j]*W[d-j] for j in range(d)))
        def V(k):
            return -sum(comb(k,j)*F[j]*W[m-j] for j in range(m))
        lifted = [sum(a*z**j*(1+z)**(m-2*j) for j,a in enumerate(p))
                  for p in allp]
        for k, row in enumerate(weights, m):
            assert V(k) == sum(a*b for a,b in zip(row,lifted))
            grid += 1
        # A circuit-hyperplane replaces r ordinary hyperplanes by one.
        assert V(r)-r*V(m) == -sum(a*z**j for j,a in enumerate(euler))
    if r in (5,6,7,8):
        g = [sum((i+1)*p[j] for i,p in enumerate(allp))
             for j in range(len(allp[0]))]
        print("rank",r,"gamma vector subtracted per block:",g)

    # Delete the first letter. A first descent forces the next
    # comparison to be an ascent (or there is no next comparison).
    width = (m+1)//2+1
    newp, newup = [], []
    for i in range(m+1):
        a = [0]*width
        for p in allp[i:]:
            for j,c in enumerate(p):
                a[j] += c
        newup.append(a.copy())
        for p in up[:i]:
            for j,c in enumerate(p):
                if c:
                    a[j+1] += c
        newp.append(a)
    allp, up = newp, newup

print("bivariate identity certified in ranks 2 through",RMAX,
      "at",grid,"integer grid points; all single-block Eulerian corrections agree")

# Is the limiting increase of B^2/(4AC) with density also true at
# every finite n? After removing a positive factor from its derivative
# in h, the numerator is linear: D0 + h*D1.
n,u = S.symbols("n u")
def choose(z,k):
    return S.prod(z-j for j in range(k))/S.factorial(k)
c = [choose(n,4)-choose(n-1-i,3-i) for i in range(4)]
A,B,C = map(S.expand,(c[0],4*c[0]+4*c[1]+2*c[2]+c[3],c[1]+2*c[2]+2*c[3]))
D0 = S.expand(B*(C+16*A)-44*A*C)
D1 = S.expand(22*(C+16*A)-32*B)
for name,q,shift in [("D0",D0,10),("D1",D1,6)]:
    den,P = S.Poly(q.subs(n,u+shift),u).clear_denoms(convert=True)
    coeff = list(reversed(P.all_coeffs()))
    print(name, "shift",shift,"scale",den,"ascending coefficients",coeff)
    assert min(coeff)>0

for N in (6,7,8,9):
    a,b,c0,d,e = [int(q.subs(n,N)) for q in (A,B,C,D0,D1)]
    hi = comb(N,5)//N
    ratios = [Fraction((b-22*j)**2,4*(a-j)*(c0-16*j)) for j in range(hi+1)]
    print("n",N,"hmax",hi,"stationary h",Fraction(-d,e),
          "integer minimizing prefixes",[j for j,v in enumerate(ratios) if v==min(ratios)],
          "minimum R",min(ratios))
```
