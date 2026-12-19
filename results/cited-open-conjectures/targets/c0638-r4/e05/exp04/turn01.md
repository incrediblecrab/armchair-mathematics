```python
from math import comb, lcm, factorial, prod
from functools import reduce
from importlib.util import find_spec

# Each series coefficient of degree s is stored multiplied by (s!)^2.
def bessel(i, n):
    # g = exp(t) J_i(2 sqrt(t))^2.  With T = theta-t:
    # (T^3-i^2 T)g + t(4T+2)g = 0.
    g, mu, occ = [0]*(n+1), [0]*(n+1), [0]*(n+1)
    h1 = h2 = 0
    for s in range(i, n+1):
        ss = s*s
        b1 = -ss*g[s-1]
        b2 = s*b1 - ss*h1
        b3 = s*b2 - ss*h2
        if s == i:
            g[s] = 1
        else:
            num = i*i*b1 - b3 - ss*(4*h1+2*g[s-1])
            g[s], rem = divmod(num, s*(s*s-i*i))
            assert rem == 0
        h1, h2 = s*g[s]+b1, ss*g[s]+b2
        # mu = exp(t) sqrt(t) J_{i-1} J_i; theta K_ii = sqrt(t) J_{i-1} J_i.
        mu[s], rem = divmod(h1+i*g[s], 2)
        assert rem == 0
        occ[s], rem = divmod(mu[s]+ss*occ[s-1], s)
        assert rem == 0
    return g, mu, occ

def occupation(n, lo, hi):
    # For d>0, d K_{i,i+d} = sqrt(t)(J_i J_{i+d-1} - J_{i-1} J_{i+d}).
    # W[N,k]=[x^k](1-x)^N Li_2(x) sums the 1/d^2 factors in its square.
    cap = n-2*lo+1
    den = reduce(lcm, range(1,cap+1), 1)**2
    w = [0]+[den//(k*k) for k in range(1,cap+1)]
    rows = {}
    for r in range(1, n-lo+1):
        odd = [0]+[b-a for a,b in zip(w, w[1:])]
        w = [0]+[b-a for a,b in zip(odd, odd[1:])]
        if r >= lo:
            a = max(0, r-hi)
            rows[r] = a, odd[a:r-lo+1], w[a:r-lo+2]

    choose2 = [comb(n,r)**2 for r in range(n+1)]
    A, B = {}, {}
    prev, _, occ = bessel(lo-1,n)
    A[lo-1] = occ[n]
    for i in range(lo,hi+1):
        g, mu, occ = bessel(i,n)
        A[i] = occ[n]
        diagonal = correction = tr = 0
        for r in range(i,n-i+1):
            s = n-r
            a, odd, even = rows[r]
            k = r-i-a
            # tr = (r!)^2 [t^r] sum_{j>i} K_jj.
            if r == i+1:
                tr = 1
            elif r > i+1:
                tr = -tr*(2*r-2)*(2*r-3)//((r-i-1)*(r+i-1))
            diagonal += choose2[r]*occ[s]*tr
            correction += choose2[r]*(
                2*r*mu[s]*odd[k]
                - s*s*(g[s-1]*even[k+1]+prev[s-1]*even[k])
            )
        correction, rem = divmod(correction,den)
        assert rem == 0
        B[i] = diagonal+correction
        assert B[i] >= 0
        prev = g
    A[hi+1] = bessel(hi+1,n)[2][n]
    return A,B

# Check both occupation counts against (1.2), including configurations
# with more than one occupied site above the marked site.
def parts(n, top):
    if not n:
        yield ()
    for v in range(min(n,top),0,-1):
        for tail in parts(n-v,v):
            yield (v,)+tail

a,b = occupation(16,2,5)
aa,bb = dict.fromkeys(a,0),dict.fromkeys(b,0)
for lam in parts(16,16):
    hooks = prod(x-y+sum(z>=y for z in lam[r+1:])+1
                 for r,x in enumerate(lam) for y in range(1,x+1))
    weight = (factorial(16)//hooks)**2
    sites = {x-r for r,x in enumerate(lam)}  # particle coordinates plus one
    for j in sites & aa.keys():
        aa[j] += weight
        if j in bb:
            bb[j] += weight*sum(h>j for h in sites)
assert (aa,bb) == (a,b)

m = 3
n,lo,hi = m**6+1,2*m**3-3*m,2*m**3+m*m
A,B = occupation(n,lo,hi)
print("n j floor(10^24 G/A^2) floor(10^24 B/A)")
for j in range(lo,hi+1):
    L = max(0,A[j]-B[j])
    G = L*L-A[j-1]*A[j+1]
    print(n,j,10**24*G//A[j]**2,10**24*B[j]//A[j])
print("Optional exact-arithmetic backends:", {p:bool(find_spec(p)) for p in ("flint","gmpy2")})
```
