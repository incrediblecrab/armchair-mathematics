```python
from itertools import combinations
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

# All-R calculation: x marks R, z=q^{-1}. Subtract [n]_t before
# taking generating functions, so the common denominator is independent of R.
A,x,z,t = ring("x,z,t", ZZ)
one = A.one
poles = (one,z,t,z*z,z*t,t*t)
den = prod(1-x*m for m in poles)

def over(*ms):
    assert len(set(ms)) == len(ms)
    return prod((1-x*m for m in poles if m not in ms), start=one)

def trunc(p,d):
    return A.from_dict({e:v for e,v in p.items() if e[0] <= d})

# W_R=h_{R-1}(1,z,t) is a linear combination of 1^R,z^R,t^R.
# Thus 2 e2(W_R)=W_R^2-W_R(z^2,t^2) uses only the six simple
# poles above, and den times its R-series has degree at most 6.
E = A.zero
for R in range(1,7):
    cells = [z**c*t**r for r in range(R) for c in range(R-r)]
    E += x**R*sum((a*b for a,b in combinations(cells,2)),start=A.zero)
E = trunc(den*E,6)
F = x*over(one,z,t)

# HHL two-mark corrections. In T the unchanged product of singleton
# weights is divided by z; the q^{-1}-exponent falls by one when both
# marks occupy the same row or adjacent rows with the upper mark rightward.
T = (x**2*over(one,z,z*z)
     + x**3*t**3*over(one,z*z,z*t,t*t)
     + x**3*z**2*t*over(z,z*z,z*t)
     + x**4*t**4*over(one,z*z,z*t,t*t))
# V: vertical pairs, unchanged weight minus the two-mark weight.
V = (x**2*z*t*over(z,z*t) - x**2*z*over(z,z*z)
     + x**3*t**3*over(one,z*z,t*t) - x**3*t**2*over(one,z*z,z*t))
hhl = -F+(1-t)*E+t*((z-1)*T+V)

# Telescope the proposed four-corner product in a first. The three
# remaining cones correspond to -[R], a<b, and a<=b respectively.
closed = (-x*over(one,t) + x**3*z**3*over(one,t,z,z*z)
          - x**2*t**2*over(t,z*z,z*t,t*t))
assert hhl == closed
print("Exact all-R GF discrepancy:", hhl-closed)
print("Common numerator coefficients for (D_R-[n]_t), by x-degree:")
for i in range(7):
    print(i, A.from_dict({(0,b,c):v for (a,b,c),v in closed.items() if a==i}))

# Check the exceptional term that attains the whole support, including
# the first k offsets. Coefficients here include the factorial.
def multiply_bracket(p,m,limit):
    acc = 0
    out = []
    for i in range(min(limit,len(p)+m-2)+1):
        if i<len(p): acc += p[i]
        if 0<=i-m<len(p): acc -= p[i-m]
        out.append(acc)
    return out

for R in (4,8,25):
    n,N,U = comb(R+1,2),comb(R+1,3),2*R-3
    k = 17
    bounds = []
    for b in range(1,R-1):
        for a in range(1,b+1):
            H = a*R-comb(a,2)
            low = k*(N-a-b-1)
            high = low+(R-2-b)+(k+R-a-1)+(2*a*k+H-1)+comb(n-3,2)
            bounds.append((low,high,a,b))
    assert min(lo for lo,hi,a,b in bounds)==k*(N-U)
    assert max(hi for lo,hi,a,b in bounds)==k*N+comb(n-2,2)
    assert all(lo>=k*(N-U+1) and hi<k*N+comb(n-2,2)
               for lo,hi,a,b in bounds if (a,b)!=(R-2,R-2))
    p = [1]
    for m in [*range(1,n-2),k+2,2*(R-2)*k+n-3]:
        p = multiply_bracket(p,m,4)
    print("R,k,full support,first five full coefficients:",
          R,k,(k*(N-U),k*N+comb(n-2,2)),p)
```
