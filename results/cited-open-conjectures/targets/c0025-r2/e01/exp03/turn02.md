```python
from fractions import Fraction as R
from functools import cache
from math import prod

@cache
def gl(d):
    return prod(2**d - 2**i for i in range(d))

@cache
def sp(s):
    return 2**(s*s) * prod(4**i-1 for i in range(1,s+1))

@cache
def orth(s, eps):
    if s == 0:
        assert eps == 1
        return 1
    return 2**(1+s*(s-1))*(2**s-eps)*prod(4**i-1 for i in range(1,s))

@cache
def gauss(n,k):
    if not 0 <= k <= n:
        return 0
    return prod(2**(n-i)-1 for i in range(k)) // prod(2**i-1 for i in range(1,k+1))

@cache
def isotropic(s,k,eps):
    # eps=0: bilinear-isotropic; otherwise totally quadratic-singular.
    if not 0 <= k <= s-(eps == -1):
        return 0
    a = prod((4**(s-i)-1 if eps == 0 else
              (2**(s-i)-eps)*(2**(s-i-1)+eps)) for i in range(k))
    b = prod(2**i-1 for i in range(1,k+1))
    assert a % b == 0
    return a//b

@cache
def mu(j):
    return (-1)**j * 2**(j*(j-1)//2)

@cache
def type_contributions(s,r,eps):
    # A subspace is W_(2s) + rad_r. eps=0 means Q nonzero on rad.
    d = 2*s+r
    z = r-(eps == 0)  # dimension of rad intersect ker(Q)
    if eps:
        aut = orth(s,eps)*gl(r)*2**(2*s*r)
    else:
        aut = sp(s)*(gl(r)//(2**r-1))*2**(2*s*(r-1))
    counts = [0]*(s+z+1)
    for k in range(s+1):
        p = isotropic(s,k,eps)
        for t in range(z+1):
            # t=intersection dimension with rad, k=projection dimension
            counts[k+t] += p*gauss(z,t)*2**(k*(z-t))
    return tuple((u,R(a*mu(d-u),aut)) for u,a in enumerate(counts) if a)

def inversion(m):
    # Witt extension: expected number of fixed subspaces of each
    # marked isometry type, fixed pointwise, is 1/|Aut(type)|.
    prob = [R(0) for _ in range(m)]
    for s in range(m+1):
        for eps in (1,-1,0):
            if s == 0 and eps == -1:
                continue
            for r in range(int(eps == 0),m-s-int(eps == 1)+1):
                for u,v in type_contributions(s,r,eps):
                    prob[u] += v
    assert all(v >= 0 and (orth(m,-1)*v).denominator == 1 for v in prob)
    return sum(v/2**u for u,v in enumerate(prob)), prob

for m in (4,8,16,32):
    delta, prob = inversion(m)
    if m == 4:
        assert delta == R(3547381,10967040)
        print("m=4: counts in O- by dimension of totally singular fixed space:",
              [int(v*orth(m,-1)) for v in prob])
    print("m =",m,"delta =",delta,"floor(10^12 delta) =",int(10**12*delta),
          "above 89/325:",delta > R(89,325))

# Uniform bound, to avoid extrapolating from a finite rank search.
# In O^-(2m,2), the two Dickson cosets specify parity of fixed dimension.
# For u=0,1 restrict to its matching parity coset, and mark a fixed
# singular u-space U. Write X=|Fix(h)/U|. P(X) <= 1{X=1} on X=4^a.
# E sum_U X^k in this coset, for k<=3, is computed by the rank j of
# a tuple modulo U. Marking a basis of its span gives a quadratic
# form on u+j coordinates, zero on U. Witt extension realizes each
# form once as an orbit, and an anisotropic transvection in the
# orthogonal complement of the span pairs the two stabilizer parities.
# All of this holds for m>=5 (u+j<=4). Quotient bases have 2^(u*j)
# lifts, cancelling the same factor from cross-terms of the form.
mom = [sum(gauss(k,j)*2**(j*(j+1)//2) for j in range(k+1)) for k in range(4)]
p = R(4096*mom[0]-1344*mom[1]+84*mom[2]-mom[3],3*15*63)
bound = R(1,2)*p + R(1,4)*p
print("uniform m>=5: conditional marked moments =",mom,
      "P(X) expectation =",p,"delta lower bound =",bound,
      "exact margin above 89/325 =",bound-R(89,325))
```
