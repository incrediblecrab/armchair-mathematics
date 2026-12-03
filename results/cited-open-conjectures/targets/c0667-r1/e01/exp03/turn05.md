```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import isqrt

# Repeat the h>=18 sieve, tightening the distance-two count where it matters.
Q = 32
P = 1 << 20
eps = F(1, P)

def sqrtbox(a, b=1):
    m = isqrt(a*P*P//b)
    return F(m, P), F(m+1, P)

@cache
def residual_upper(e):
    return 2 + sqrtbox(e*e+4)[1]

@cache
def cell(z):
    zl, rl = F(z, Q), sqrtbox(z, Q)[0]
    xh = sqrtbox(z+1, Q)[1] + eps
    cap = (xh-1/xh-xh/(xh*xh-1))/(1-eps)
    nums = [1,z+1]
    even = odd = 1
    for _ in range(49):
        even, old = (z+1)*odd-Q*even, odd
        odd = even-Q*old
        nums.extend((even*even, (z+1)*odd*odd))
    return zl, rl, cap, nums

def possible_ball(D, E, j, N, smax, zl, rl):
    if D < 2:
        return True
    # For s distance-two vertices, exactly q=E+j+1-s vertices are
    # outside the radius-two ball and the chosen length-D path.
    # Each nonleaf at distance two needs its own distance-three child;
    # at most one such child lies on the path. Every distance-two leaf
    # has coordinate at most 1/r times the maximum coordinate.
    for s in range(min(smax,E+j+1)+1):
        q = E+j+1-s
        b = min(s, q+1)
        if zl <= N-j+b+(s-b)/rl:
            return True
    return False

before, after = set(), set()
for h in range(18,99):
    invU = max((k-1)**(h-k) for k in range(3,h))
    assert invU > max(P,3*h**3)
    for N in range(4,h):
        for z in range(Q*N,min(Q*(N+1),Q*(h-1)+1)):
            zl,rl,cap,nums = cell(z)
            W = max(F(1,h),rl*(rl-1)/(2*(h-rl-1)))
            for E in range(h-N+1):
                D = h-N-E
                cn = cap.numerator*nums[D]
                cd = (cap.denominator*invU) << (5*D)
                if W.numerator*cd > W.denominator*cn:
                    break
                smax = int((E+1)*(2+1/(rl-1)))
                for j in range(min(smax,N-1)+1):
                    s = min(smax,E+j+1)
                    delta = zl-residual_upper(E+j)
                    if delta > 0:
                        if (zl-N+j)*delta > s:
                            continue
                        w = 1/(2+2*s/(delta*delta))
                        if w.numerator*cd > w.denominator*cn:
                            continue
                    key = (h,N,E,j)
                    before.add(key)
                    if possible_ball(D,E,j,N,smax,zl,rl):
                        after.add(key)

print("Before strengthened distance-two count:",
      sorted(Counter((E,j) for h,N,E,j in before).items()))
print("After strengthened count:", sorted(after), flush=True)

# For each surviving broom the ANY-partner bound is itself a difference
# of two broom Perron roots. Keeping just the new center and an edge of
# the partner extends the smaller broom's handle by exactly three edges.
def cut(k,t,loop,S):
    # Hub has k leaves; handle length is t; last vertex has diagonal 'loop'.
    # Successive positive pivots test m/S strictly above the largest root.
    def pd(m):
        if m <= 0:
            return False
        a,b = m,m*m-k*S*S
        for _ in range(t):
            if b <= 0:
                return False
            a,b = b,m*b-S*S*a
        return b > loop*S*a
    lo, hi = 0, (k+4)*S
    assert not pd(lo) and pd(hi)
    while hi-lo>1:
        m = (lo+hi)//2
        if pd(m):
            hi = m
        else:
            lo = m
    return hi

unresolved = []
bounds = []
for h,N,E,j in sorted(after):
    if E or j or h-N<1:
        unresolved.append((h,N,E,j))
        continue
    t = h-N
    invU,k = max(((i-1)**(h-i),i) for i in range(3,h))
    S = 1 << (invU.bit_length()+24)
    base, ext = (cut(N-1,t+extra,0,S) for extra in (0,3))
    lb = F(ext-base-1,S)

    # At the smallest possible order n0=2h+2, split the comparator across
    # its middle edge. Rank-one interlacing gives its top two eigenvalues
    # from the +1 and -1 reflection blocks, respectively.
    co_minus, co_plus = (cut(k,h-k,sgn,S) for sgn in (-1,1))
    ub0 = F(co_plus-co_minus+1,S)
    # For n>=2h+3, Theorem 3.1 gives <= 1/(invU*sqrt(k-1)).
    ub_tail = F(1,invU*isqrt(k-1))
    ub = max(ub0,ub_tail)
    print("h,N,t,comet k:", (h,N,t,k),
          "grid:",S, "broom cuts:",(base,ext),
          "comet reflection cuts:",(co_minus,co_plus),
          "uniform lower ratio, rounded down in units 1/1024:",
          (1024*lb)//ub)
    if lb <= ub:
        unresolved.append((h,N,E,j))
    bounds.append((lb/ub,h,N))
print("Weakest remaining-broom ratio certificate:", min(bounds) if bounds else None)
print("Unresolved keys, 18<=h<=98:", unresolved)
```
