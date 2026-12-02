```python
from math import comb, factorial
from fractions import Fraction
from functools import reduce
from itertools import zip_longest
import numpy as np

# u=1/q, t=q*z.  F_r(u,z)=q^(-binom(r,2))*G_r(q*z).
# Certify all real u in [0,1/2] by exhibiting common sign separators
# at the three vertices of the (m,ell) triangle, not just at sampled q.
R = 23
bits = factorial(R).bit_length()+1
base = 1 << bits
mask = base-1
G, H, row = [(1,)], [[1]], [1]
for r in range(1,R+1):
    row = [1]+[row[k-1]+(row[k] << (bits*k)) for k in range(1,r)]+[1]
    h = [1 << (bits*comb(r,2))]+[0]*(r-1)
    for k in range(r-1):
        w = row[k] << (bits*comb(r-k,2))
        dif = [0]*(r+1)
        for i,v in enumerate(H[k]):
            dif[i+1] += v
            dif[i+r-k] -= v
        v = 0
        for i in range(1,r):
            v += dif[i]
            h[i] += w*v
    H.append(h)
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
    G.append(tuple(g))

def trim(a):
    while len(a)>1 and not a[-1]:
        a.pop()
    return a

F = [[]]
for r in range(1,R+1):
    f = []
    for i,v in enumerate(G[r]):
        # Each digit is an inversion-refined descent-set count, <= r!.
        n = comb(r,2)-i
        coeff = [0]*(n+1)
        for k in range(n,-1,-1):
            coeff[k] = v & mask
            v >>= bits
        assert not v and sum(coeff)<=factorial(r)
        f.append(trim(coeff))
    F.append(f)

def scale_by_one_minus_u(p,n,shift=0):
    a = [0]*(len(p)+n+shift)
    for k in range(n+1):
        w = (-1)**k*comb(n,k)
        for i,c in enumerate(p):
            a[k+i+shift] += w*c
    return trim(a)

def sub(p,s):
    return trim([a-b for a,b in zip_longest(p,s,fillvalue=0)])

def vertices(r):
    f = F[r]
    v1,v2 = [],[]
    for i,p in enumerate(f):
        g = F[r-1][i] if i<len(F[r-1]) else [0]
        h = F[r-2][i-1] if 1<=i<=len(F[r-2]) else [0]
        v1.append(sub(p,scale_by_one_minus_u(g,r-1)))
        v2.append(sub(sub(p,scale_by_one_minus_u(g,r-2)),
                      scale_by_one_minus_u(h,r-2,r-2)))
    return (f,v1,v2)

def at_z(f,z):
    n,d = z.numerator,z.denominator
    p = [0]*max(map(len,f))
    for k,g in enumerate(f):
        w = n**k*d**(len(f)-1-k)
        for j,c in enumerate(g):
            p[j] += c*w
    return trim(p)

def interval_sign(p,a,b,den,sign):
    # Horner range, scaled by a positive power of den at each stage.
    lo = hi = sign*p[-1]
    h = 1
    for v in reversed(p[:-1]):
        h *= den
        t = sign*v*h
        lo = t + lo*(a if lo>=0 else b)
        hi = t + hi*(b if hi>=0 else a)
    return lo>0

def taylor_sign(p,a,b,den,sign):
    # Exact power expansion about (a+b)/(2*den).  A single Taylor
    # coefficient can be recovered in O(n) via homogeneous Horner.
    # Bound the tail even when naive interval Horner loses cancellation.
    c,s = a+b,2*den
    deg = len(p)-1
    powers = [1]
    for j in range(deg):
        powers.append(powers[-1]*s)
    margin = 0
    hw = 1
    for j in range(deg+1):
        val = p[deg]*comb(deg,j)
        for k in range(deg-1,j-1,-1):
            val = val*c + p[k]*comb(k,j)*powers[deg-k]
        if not j:
            margin = sign*val
        else:
            hw *= b-a
            margin -= abs(val)*hw
        if margin<=0:
            return False
    return True

def candidates(r,u):
    # Floating point only proposes rational separators. Every reported
    # separator is subsequently verified using integer arithmetic alone.
    f = F[r-1]
    v = [float(np.polynomial.polynomial.polyval(u,p)) for p in f]
    roots = np.roots(v[::-1])
    if any(abs(x.imag)>1e-8*max(1,abs(x.real)) for x in roots):
        raise ArithmeticError(("proposal precision",r,u))
    roots = sorted((float(x.real) for x in roots),reverse=True)
    d = (r-1)//2
    return [Fraction(round(x*10**10),10**10) for x in roots[:d-1]]

def positive_leading(p):
    def cover(a,b,den,depth):
        if interval_sign(p,a,b,den,1) or taylor_sign(p,a,b,den,1):
            return True
        if depth==12:
            return False
        return (cover(2*a,a+b,2*den,depth+1) and
                cover(a+b,2*b,2*den,depth+1))
    return cover(0,1,2,0)

all_leaves = 0
for r in range(7,R+1):
    fs = vertices(r)
    # The constant coefficient is 1, 1-(1-u)^(r-1), or
    # 1-(1-u)^(r-2); it is strictly positive for every finite q.
    assert all(positive_leading(f[-1]) for f in fs)
    leaves, unresolved, deepest = [],[],0
    def certify(a,b,den,depth):
        global deepest
        deepest = max(deepest,depth)
        zs = candidates(r,(a+b)/(2*den))
        assert all(z<0 for z in zs) and all(x>y for x,y in zip(zs,zs[1:]))
        good = True
        for j,z in enumerate(zs,1):
            sign = (-1)**j
            for f in fs:
                p = at_z(f,z)
                if not (interval_sign(p,a,b,den,sign) or
                        taylor_sign(p,a,b,den,sign)):
                    good = False
                    break
            if not good:
                break
        if good:
            leaves.append((a,b,den))
        elif depth<13:
            certify(2*a,a+b,2*den,depth+1)
            certify(a+b,2*b,2*den,depth+1)
        else:
            unresolved.append((a,b,den))
    certify(0,1,2,0)
    assert sum((Fraction(b-a,den) for a,b,den in leaves+unresolved),
               Fraction(0))==Fraction(1,2)
    all_leaves += len(leaves)
    print("rank",r,"degree",(r-1)//2,"certified u-intervals",len(leaves),
          "max depth",deepest,"unresolved",len(unresolved),unresolved[:2],flush=True)
    if unresolved:
        break
print("Total certified intervals:",all_leaves)
```
