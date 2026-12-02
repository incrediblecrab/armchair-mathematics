```python
from fractions import Fraction as F
from itertools import product
from math import comb

def plane_profiles(q):
    v = q*q + q + 1
    profiles = set()
    for g in range(3, v+1):
        pairs = comb(g, 2)
        for large in product(*(range(1 + min(v, pairs//comb(l, 2)))
                               for l in range(3, q+2))):
            z = dict(zip(range(3, q+2), large))
            z[2] = pairs - sum(comb(l, 2)*z[l] for l in large_sizes(q))
            z[1] = (q+1)*g - sum(l*z[l] for l in range(2, q+2))
            z[0] = v - sum(z.values())
            if min(z.values()) < 0:
                continue
            M = sum((l-1)*z[l] for l in range(2, q+2))
            m = M-g+1
            u = sum(l*z[l] for l in range(2, q+2))-g
            if m > 0 and g*(g-1) <= M*min(q+1, g-1):
                profiles.add((g, m, u))
    return sorted(profiles)

def large_sizes(q):
    return range(3, q+2)

def certify_margin(q, intervals):
    profiles = plane_profiles(q)
    cap = q**3
    for first,last,s in intervals:
        worst, witness, cases = None, None, 0
        for n in range(first,last+1):
            for g,m,u in profiles:
                w = n-g
                for j in range(2,q+2):
                    if not j <= w <= j*cap:
                        continue
                    v,r = divmod(w,j)
                    balanced = [v+1]*r + [v]*(j-r)
                    extreme = [1]*j
                    left = w-j
                    for i in range(j):
                        add = min(left,cap-1)
                        extreme[i] += add
                        left -= add
                    assert not left
                    H = g+extreme[0]
                    M = m+g-1
                    L = F(g*(g-1),M)
                    R = F(H*n,(H-1)*(n-1))
                    S = H*n/((H-L)*(n-L))
                    # Upper bound on the plane's G(-s) contribution divided
                    # by its positive A contribution is alpha + beta/T.
                    alpha = ((1+3*s+s*s)*m - (s+s*s)*u*R - s*M*S)/m
                    beta = (s*s*u-(s+s*s)*m)/m
                    part = extreme if beta >= 0 else balanced
                    T = (sum(F(d,g+d) for d in part)-F(w,n))/(j-1)
                    assert T > 0
                    ub = alpha + beta/T
                    cases += 1
                    if worst is None or ub > worst:
                        worst,witness = ub,(n,g,m,u,j,part)
        assert worst < 0
        print("q, n range, separator:",q,(first,last),-s)
        print("profile/partition cases:",cases,"max upper bound G(-s)/A:",worst)
        print("maximizing relaxed case (n,g,m,u,j,partition):",witness)
        # G(-s) <= -epsilon*A implies s*B >= (1+epsilon)*A+s^2*C.
        # Thus B^2 >= (1+epsilon)*4*A*C, for every individual restriction.
        print("certified pointwise B^2/(4AC) lower bound:",1-worst,flush=True)

certify_margin(3,[(5,121,F(3,5))])
certify_margin(4,[(5,83,F(11,16)),(84,341,F(1))])
```
