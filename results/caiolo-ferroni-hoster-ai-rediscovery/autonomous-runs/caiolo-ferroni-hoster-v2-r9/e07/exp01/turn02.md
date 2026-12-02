```python
from functools import cache
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

# Try to certify *all* field sizes and factor ranks in truncation ranks 5 and 6.
# Q=q-2, S=s-2. Y and N are nonnegative point-count surpluses.
R, Q, S, Y, N = ring("Q,S,Y,N", QQ)
one, zero = R.one, R.zero
q, s = Q+2, S+2

def prod(xs):
    p = one
    for v in xs:
        p = p*v
    return p

def total(xs):
    return sum(xs, zero)

@cache
def pts(f, side):
    return total((q if side == 0 else s)**j for j in range(f))

@cache
def gauss(n, k, side):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    v = q if side == 0 else s
    return gauss(n-1,k-1,side) + v**k*gauss(n-1,k,side)

def choose(p, k):
    return prod(p-i for i in range(k))*QQ(1, factorial(k))

@cache
def span(h, k):
    if h > k:
        return zero
    return choose(pts(h,1), k) - total(
        gauss(h,j,1)*span(j,k) for j in range(h))

# With p the number of ambient points, return D*[ambient choose i]_v.
# D=prod_{l=1}^d v^(l-1)*points(l,v) is strictly positive.
def scaled_gaussians(p, d, side):
    v = q if side == 0 else s
    return [prod(p-pts(j,side) for j in range(i)) *
            prod(v**(l-1)*pts(l,side) for l in range(i+1,d+1))
            for i in range(d+1)]

def rows(r):
    return [[zero for _ in range(l//2+1)] for l in range(r)]

def add(row, p, c):
    if c:
        for j, v in enumerate(p):
            row[j] = row[j]+v*c

# From JW=I and H*=J Z(-x), in gamma coordinates:
# g_{l+1}=row_l-g_l-t*g_{l-1}, gamma(J_top)=g_r+t*g_{r-1}.
def solve(rows_, inverse=False):
    prev, cur = (), ()
    for row in rows_:
        p = row.copy()
        for j,c in enumerate(cur):
            p[j] = p[j]-c
        for j,c in enumerate(prev):
            p[j+1] = p[j+1]-c
        prev, cur = cur, p
    if not inverse:
        return cur
    out = cur + [zero]*((len(rows_)//2+1)-len(cur))
    for j,c in enumerate(prev):
        out[j+1] = out[j+1]+c
    return tuple(out)

@cache
def mixed(i, k):
    if i+k == 0:
        return (one,)
    sr = rows(i+k)
    for u in range(i+1):
        for v in range(k+1):
            if (u,v) != (i,k):
                add(sr[u+v], mixed(u,v), gauss(i,u,0)*comb(k,v))
    return solve(sr, True)

def direct_rows(r, ax, n):
    sr = rows(r)
    bk = [choose(n,k) for k in range(r)]
    for i,c in enumerate(ax):
        for k in range(r-i):
            add(sr[i+k], mixed(i,k), c*bk[k])
    return solve(sr)

def free_rows(r, a, n, sb, upper):
    sr = rows(r)
    bk = [sb[0]*choose(n,k) for k in range(r)]
    for h, p in enumerate(upper):
        if a+h < r:
            add(sr[a+h], p, sb[h])
    for i in range(a):
        for k in range(r-i):
            # Count subsets whose nullity is strictly below a-i by
            # subtracting each forbidden span, including the zero span.
            c = bk[k] - total(sb[h]*span(h,k)
                              for h in range(min(len(sb)-1,i+k-a)+1))
            add(sr[i+k], mixed(i,k), gauss(a,i,0)*c)
    return sr

@cache
def upper_j(a, f):
    sr = free_rows(a+f, a, pts(f,1),
                   [gauss(f,h,1) for h in range(f+1)],
                   [upper_j(a,h) for h in range(f)])
    return solve(sr, True)

def at(p, args):
    return sum(c*prod_int(v**i for v,i in zip(args,mon)) for mon,c in p.items())

def prod_int(xs):
    out = 1
    for x in xs:
        out *= x
    return out

def certificate(label, g, checks=()):
    for args, scale, expected in checks:
        assert tuple(at(p,args) for p in g) == tuple(scale*v for v in expected)
    A,B,C = g
    den = 4*A*C
    num = B**2
    disc = num-den
    origin = (0,0,0,0)
    # Strictly positive constant plus nonnegative higher coefficients certifies
    # positivity everywhere on the closed orthant, not just at integer samples.
    positive = all(p.get(origin,0)>0 and min(p.values())>=0 for p in (A,B,C,disc))
    if positive:
        lb = min(num.get(mon,0)/v for mon,v in den.items())
        print(label, "PASS; disc terms, constant, floor(1024*coeffwise ratio bound):",
              len(disc), disc[origin], int(1024*lb), flush=True)
    else:
        print(label, "INCONCLUSIVE; negative monomial counts A,B,C,disc:",
              [sum(c<0 for c in p.values()) for p in (A,B,C,disc)],
              "first negative in disc:", next(((m,c) for m,c in disc.items() if c<0),None),
              flush=True)

for r in (5,6):
    m = r-1
    # When a+2>=r, simplicity of B makes the rank-r truncation identical
    # to the truncation of A direct sum a free matroid on n=|E(B)| points.
    for a in (m-1, None):
        ax = ([gauss(a,i,0) for i in range(a+1)] if a is not None
              else scaled_gaussians(pts(m,0)+Y, m, 0))
        for n in ((3+N,) if a is not None else (one,3+N)):
            checks = []
            if r == 5 and a == 3:
                checks = [((0,0,0,2),1,(145,1797,879)),
                          ((0,0,0,4),1,(413,5046,2444))]
            certificate((r, "a="+str(a) if a is not None else "a>="+str(m),
                         "n=1" if n==one else "n>=3"),
                        direct_rows(r,ax,n), checks)
    for a in range(1,m-1):
        # b >= r-a = d+1, so n = points(d+1,s) + N with N>=0.
        # All forbidden spans and all retained upper flats have dimension <=d.
        d = m-a
        n = pts(d+1,1)+N
        sb = scaled_gaussians(n,d,1)
        g = solve(free_rows(r,a,n,sb,[upper_j(a,h) for h in range(d+1)]))
        checks = []
        if (r,a)==(5,2):
            checks = [((2,0,0,0),6,(147,1901,945))]
        if (r,a)==(6,3):
            checks = [((0,0,0,0),6,(455,13259,23435))]
        certificate((r,"a="+str(a),"b>="+str(d+1)),g,checks)
```
