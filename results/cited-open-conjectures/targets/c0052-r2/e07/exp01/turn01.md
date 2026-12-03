```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from itertools import product

@cache
def D(n, A, B):
    # [w^n](1-w)^(-A)(1+w)^(-B)
    if n < 0:
        return 0
    M, d = max(A, B), abs(A-B)
    if not M:
        return int(n == 0)
    v = sum(comb(d, j)*comb((n-j)//2 + M-1, M-1)
            for j in range(n % 2, min(n, d)+1, 2))
    return -v if B > A and n % 2 else v

@cache
def change(k, e, m):
    # [y^m](y+1)^(2k-2e)(y-1)^(2e)
    return sum((-1)**j*comb(2*e, j)*comb(2*k-2*e, m-j)
               for j in range(max(0, m-2*k+2*e), min(m, 2*e)+1))

@cache
def groups(p, r):
    s = (p+r) % 2
    k = 4+s
    scale = factorial(k)**2
    out = []
    for a in range(1, min(k, (p+1)//2)+1):
        h, l = p+1-2*a, k-a
        diag = [0]*(k+1)
        for b in range(a+1):
            A, B = 2*(a-b), 2*b
            pre = ((-1)**b*comb(a,b)*comb(p-a,a-1)*D(p-a,A,B))
            if not l:
                diag[b] += scale//a * pre * D(r,A,B)
            elif r-2*l+h >= 0:
                # Take the u-coefficient of the outer (l-1) derivatives
                # first; only the derivative of w^h H_a(B_w,C_w) remains.
                fac = scale//(a*l)*comb(r-l+h-1,l-1)*pre
                for c in range(l+1):
                    e = b+c
                    U, V = 2*(k-e), 2*e
                    diag[e] += fac*(-1)**c*comb(l,c)*(
                        h*D(r-l,U,V) + A*D(r-l-1,U+1,V)
                        - B*D(r-l-1,U,V+1))
        coeff = []
        for j in range(5):
            n = sum(v*change(k,e,2*j+s) for e,v in enumerate(diag))
            q, rem = divmod(n, scale*4**k)
            assert rem == 0
            coeff.append(q)
        c0,c1,c2,c3,c4 = coeff
        assert (c0,c1) == (c4,c3)
        g1 = c1-4*c0
        out.append((c0, g1, c2-6*c0-2*g1))
    return tuple(out)

@cache
def gamma(p,r):
    return tuple(map(sum, zip(*groups(p,r))))

assert gamma(5,3) == (1,174,286)

def diffs(xs):
    a = list(xs)
    b = []
    while a:
        b.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return b

def newton(grid):
    return [v for col in zip(*(diffs(row) for row in grid)) for v in diffs(col)]

def describe(xs):
    return (len(xs), sum(x<0 for x in xs), sum(x==0 for x in xs),
            min(xs), sum(x>0 for x in xs))

# Each gamma coordinate has degree <= 3k-2 in each unbounded
# variable separately on its fixed-parity grid. Test the quadrant,
# its two strips, and the finite corner, without extrapolating across
# a small-parameter cutoff. Coordinates on each grid increase by 2.
for s in (0,1):
    k = 4+s
    b = 3*k-2
    ps = list(range(2,2*k,2))
    rs = list(range(2-s,2*k+s,2))
    for label, fn, deg in [
        ("16*(-G(-1/4))", lambda a,b,c: 4*b-16*a-c, b),
        ("discriminant", lambda a,b,c: b*b-4*a*c, 2*b),
        ("limit-strength margin", lambda a,b,c: b*b-(36 if not s else 20)*a*c, 2*b)
    ]:
        P = [2*k+2*j for j in range(deg+1)]
        R = [2*k+s+2*j for j in range(deg+1)]
        def v(p,r):
            return fn(*gamma(p,r))
        quad = newton([[v(p,r) for r in R] for p in P])
        stripP = [x for p in ps for x in diffs(v(p,r) for r in R)]
        stripR = [x for r in rs for x in diffs(v(p,r) for p in P)]
        corner = [v(p,r) for p,r in product(ps,rs) if p+r>=8]
        print("s",s,label,"(count,negative,zero,min,positive):",
              [describe(z) for z in (quad,stripP,stripR,corner)])
    print("first case",s, "p,r,gamma", (2,6+s,gamma(2,6+s)))

def iroot(n,d):
    lo, hi = 0, 1 << ((n.bit_length()+d-1)//d)
    while hi-lo>1:
        m = (lo+hi)//2
        if m**d <= n:
            lo=m
        else:
            hi=m
    return lo

# Exact fixed-point readouts: floor(10^6 * weight share), and
# floor(10^9 * 4*g0*g2/g1^2). At beta=3 use endpoint-balancing lambda.
for s,beta in product((0,1),(2,3,4)):
    k=4+s
    for p in (32,1024,2**20):
        r = (2*iroot(p**(3*(k-1))//(2**(k-1)*factorial(2*k-1)), k-1)+s
             if beta==3 else p**beta+s)
        W = [16*a+4*b+c for a,b,c in groups(p,r)]
        a,b,c = gamma(p,r)
        print("regime",s,beta,p,r, [10**6*w//sum(W) for w in W],
              10**9*4*a*c//(b*b))
```
