```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from math import isqrt

# Can a single smaller branch H survive when 18 <= h <= 98, even if
# the resonant partner is unrestricted? For n >= 2h+2, Theorem 3.1
# gives the uniform same-order comet comparator U=1/max_k (k-1)^(h-k).
# Sieve by D=distance to nearest Perron maximum, E=h-floor(r^2)-D,
# and j=floor(r^2)-degree(maximum). No generation of trees by order.

Q = 32
B = 20
P = 1 << B
eps = F(1, P)
def sqrtbounds(num, den=1):
    m = isqrt(num*P*P//den)
    return F(m, P), F(m+1, P)

@cache
def residual_M(budget):
    return 2 + sqrtbounds(budget*budget+4)[1]

@cache
def grid(z):
    lo = F(z, Q)
    rlo = sqrtbounds(z,Q)[0]
    xhi = sqrtbounds(z+1,Q)[1]+eps
    # If g <= U, x=r+U has F_Schur(x)>=0. The partner response
    # is >=x/(x^2-1); the smaller branch contributes at least
    # alpha^2/U + (1-2alpha^2)/x, by bipartite spectral pairing.
    # Thus alpha^2 <= U*cap, using x>=2 and U<eps.
    cap = (xhi-1/xhi-xhi/(xhi*xhi-1))/(1-eps)
    # Exact p_i(sqrt((z+1)/Q))^2 = nums[i]/Q^i.
    nums = [1,z+1]
    even = odd = 1
    for _ in range(49):
        even, odd0 = (z+1)*odd-Q*even, odd
        odd = even-Q*odd0
        nums.extend((even*even,(z+1)*odd*odd))
    return lo,rlo,cap,nums

surv = defaultdict(set)
for h in range(18,99):
    invU = max((k-1)**(h-k) for k in range(3,h+1))
    assert invU > P and invU > 3*h**3
    # If r<=2, transfer at 2 gives alpha^2 >= 1/(h*p_D(2)^2)
    # >= h^-3, whereas compression requires alpha^2 <= U*(r+U).
    for N in range(4,h):
        for z in range(Q*N,min(Q*(N+1),Q*(h-1)+1)):
            zl,rl,cap,nums = grid(z)
            W = max(F(1,h),rl*(rl-1)/(2*(h-rl-1)))
            for E in range(h-N+1):
                D = h-N-E
                cn = cap.numerator*nums[D]
                cd = (cap.denominator*invU) << (5*D)
                # Transfer gives W <= p_D(r)^2*U*cap. If it fails,
                # it fails for smaller D too.
                if W.numerator*cd > W.denominator*cn:
                    break
                smax = int((E+1)*(2+1/(rl-1)))
                for j in range(min(smax,N-1)+1):
                    s = min(smax,E+j+1)
                    delta = zl-residual_M(E+j)
                    if delta > 0:
                        if (zl-N+j)*delta > s:
                            continue
                        w = 1/(2+2*s/(delta*delta))
                        if w.numerator*cd > w.denominator*cn:
                            continue
                    surv[h,N,E,j].add(z)

print("Surviving (h,N,E,j) counts by (E,j):",
      sorted(Counter((E,j) for h,N,E,j in surv).items()))
print("Surviving branch orders:", sorted({h for h,N,E,j in surv}))
print("First surviving non-broom cases (h,N,E,j,zmin,zmax), square-radius grid 1/32:",
      [(h,N,E,j,min(v),max(v)) for (h,N,E,j),v in surv.items() if E+j][:100])

# E+j=0 and D>=1 specifies the rooted broom completely. Test its
# exact tip response against the universal one-edge partner bound.
def broom_excluded(h,N,E):
    t = h-N-E
    assert t >= 1 and E == 0
    k = N-1
    invU = max((i-1)**(h-i) for i in range(3,h+1))
    scale = 1 << (invU.bit_length()+22)
    def evaluate(m):
        a,b = m,m*m-k*scale*scale
        for i in range(t):
            if b <= 0:
                return None
            a,b = b,m*b-scale*scale*a
        return (a,b) if b>0 else None
    lo,hi = 0,16*scale
    assert evaluate(hi) is not None
    while hi-lo>1:
        m = (lo+hi)//2
        if evaluate(m) is None:
            lo=m
        else:
            hi=m
    m = hi+(scale+invU-1)//invU
    a,b = evaluate(m)
    # At m/scale >= r+U, certify f_H(x)+x/(x^2-1)>x.
    return scale**2*(m*m-scale**2)*a > m*(m*m-2*scale**2)*b

unresolved = []
for key in sorted(surv):
    h,N,E,j = key
    if E+j or not broom_excluded(h,N,E):
        unresolved.append(key)
print("Still unresolved after exact broom test:", len(unresolved))
print("Unresolved keys:", unresolved[:180])
print("Smaller orders with uniform exclusion against every larger partner:",
      [h for h in range(18,99) if all(key[0]!=h for key in unresolved)])
```
