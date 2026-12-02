```python
import numpy as np
from time import monotonic

# At height h the last-level occupancy of C has base-b digits
# (r-1, r-2, ..., r-2, r-1) in the root case. In the fringe case it
# is the height-three occupancy times b**(h-3).
def make_case(region, h, a, c):
    if region == "root":
        r = 2+a
        b = r+c
        digits = [r-1] + [r-2]*(h-2) + [r-1]
        branch = [r] + [b]*(h-1)
    else:
        if region == "fringe-high":
            b,r = 3+2*a+c, 2+a+c
            digits = [r, 2*r-1-b, r]
        else:
            r = 1+a
            b = 2*r+c
            digits = [r-1, 2*r-1, r]
        branch = [b+1] + [b]*(h-1)
        branch[h-2] = r

    par, mult = [-1], [1]
    def child(p, m):
        par.append(p)
        mult.append(m)
        return len(par)-1
    def full(p, m, height):
        p = child(p,m)
        for _ in range(height):
            p = child(p,b)
    def prefix(p, i):
        j = h-i
        q = digits[i]
        has_partial = int(i+1 < len(digits))
        unused = b+(i==0)-q-has_partial
        assert min(q,unused) >= 0
        # Retain zero-multiplicity groups so every cell expression is
        # the same polynomial throughout the entire parameter quadrant.
        full(p,q,j-1)
        if has_partial:
            prefix(child(p,1),i+1)
        if j >= 2:
            full(p,unused,j-2)
    prefix(0,0)
    return ([-1]+list(range(h)),[1]+branch), (par,mult)

def iterates(tree, k):
    par, mult = tree
    count, depth = [1], [0]
    for i in range(1,len(par)):
        count.append(count[par[i]]*mult[i])
        depth.append(depth[par[i]]+1)
    moment = [w*d for w,d in zip(count,depth)]
    x = [1]*len(par)
    for it in range(k+1):
        mass = x.copy()
        for i in range(len(x)-1,0,-1):
            mass[par[i]] += mult[i]*mass[i]
        y = [sum(w*z for w,z in zip(moment,x))]
        for i in range(1,len(x)):
            y.append(y[par[i]]+mass[0]-2*mass[i])
        if it == k:
            return sum(count),x,y
        x = y

def cross(region,h,k,a,c):
    T,C = make_case(region,h,a,c)
    n,x,y = iterates(T,k)
    m,u,v = iterates(C,k)
    assert n == m
    return [yi*uj-xi*vj for xi,yi in zip(x,y) for uj,vj in zip(u,v)]

def certify(region,h,k):
    origin = cross(region,h,k,0,0)
    if min(origin) <= 0:
        return False, ("constant", min(origin))
    # Entries of each distance quotient have total degree at most h.
    # This also follows directly from subtree mass and edge rerooting:
    # each input coordinate is multiplied by at most h branch factors.
    d = (2*k+1)*h
    rows = [np.array([cross(region,h,k,a,c) for c in range(d-a+1)],
                     dtype=object) for a in range(d+1)]
    for s in range(d+1):
        u = rows[0]
        for t in range(d-s+1):
            coeff = u[0]
            if np.any(coeff < 0):
                return False, ("mixed difference",s,t,int(np.argmin(coeff)),min(coeff))
            u = u[1:] - u[:-1]
        rows = [y-x[:-1] for x,y in zip(rows,rows[1:])]
    # Positive constants and nonnegative mixed differences imply strict
    # positivity everywhere on N^2 by bivariate Newton interpolation.
    return True, (len(origin), (d+1)*(d+2)//2, min(origin))

start = monotonic()
for h in range(4,10):
    for region in ("root","fringe-low","fringe-high"):
        if monotonic()-start > 215:
            print("stopped before",h,region,"to respect run limit",flush=True)
            raise SystemExit
        ok,details = certify(region,h,2)
        print("h",h,region,"ALL CERTIFIED" if ok else "unresolved",
              "(cross polynomials, coefficients per polynomial, least constant)"
              if ok else "obstruction", details, flush=True)
```
