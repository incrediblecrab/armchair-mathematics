```python
from functools import cache
from itertools import accumulate
from math import comb
from time import monotonic
import sympy as s

m, y = s.symbols("m y")
endpoints = [
    [[-6,-84,-420,-840,-294,924,720], [-250,-2247,-6615,-5635,7756,20475,12542],
     [-232,-1302,-1400,12250,42980,46431,22751], [272,1176,3500,6090,10808,7854,3060]],
    [[1,21,175,735,1624,1764,720], [114,1743,10500,31745,50603,40271,12542],
     [720,8988,44100,108535,140791,90839,22751], [272,2856,11900,24990,27608,14994,3060]]
]
for k, rows in zip((0,7), endpoints):
    a,b,c,d = [s.Poly.from_list(row[::-1], m) for row in rows]
    cert = (d, a-b+c-d, -64*a+16*b-4*c+d, a)
    mins = [min(f.shift(2).all_coeffs()) for f in cert]
    assert min(mins) > 0
    print("rank 7, k =", k, "minimum shifted coefficients of",
          "(LC, G(-1), -64G(-1/4), G(0)) =", mins, flush=True)

# For higher full ranks, find fixed rational separators from the limiting
# gamma polynomial. Certify the integer tail by forward differences and the
# entire remaining prefix by square-free Sturm counts.
R = 48
@cache
def rows(M):
    W,T,out = [1],[[1]],[()]
    for r in range(1,R+1):
        c = 1+(r-1)*M
        W = [c*a+b for a,b in zip(W+[0], [0]+W)]
        diff = [0]*(r+1)
        for b in range(r-1):
            for i,v in enumerate(T[b]):
                w = W[b]*v
                diff[i+1] += w
                diff[i+r-b] -= w
        T.append(list(accumulate(diff))[:r])
        h = T[r].copy()
        for b in range(r):
            for i,v in enumerate(T[b]):
                h[i] += W[b]*v
        assert h == h[::-1]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
        out.append(tuple(g))
    return out

def sturm(g):
    P = s.Poly.from_list(g[::-1], y, domain=s.ZZ)
    Q = P.sqf_part()
    seq = Q.subresultants(Q.diff())
    d = Q.degree()
    if [p.degree() for p in seq] != list(range(d,-1,-1)):
        return P.degree(), d, Q.count_roots(-s.oo,0)
    L, Z = [], []
    for i,p in enumerate(seq):
        sign = (-1)**(i*(i-1)//2)
        L.append(s.sign(sign*(-1)**p.degree()*p.LC()))
        Z.append(s.sign(sign*p.TC()))
    def V(v):
        a = [z for z in v if z]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return P.degree(), d, V(L)-V(Z)

def forward_positive(vals):
    if vals[0] <= 0:
        return False
    while vals:
        if vals[0] < 0:
            return False
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return True

start = monotonic()
for r in range(25,R+1):
    n, d = r-1, (r-1)//2
    # n! times the m^n coefficient; degree <= n by telescoping rank drops.
    lim = [sum((-1)**(n-j)*comb(n,j)*rows(2+j)[r][i] for j in range(n+1))
           for i in range(d+1)]
    assert lim[-1] > 0 and sturm(lim) == (d,d,d)
    P = s.Poly.from_list(lim[::-1],y,domain=s.ZZ).primitive()[1]
    roots = P.intervals(eps=s.Rational(1,2**r))
    assert len(roots) == d and all(mult==1 for _,mult in roots)
    sep = [(roots[i][0][1]+roots[i+1][0][0])/2 for i in range(d-1)]
    weights = [[0]*d+[1], [1]+[0]*d]
    for i,z in enumerate(sep):
        p,q = map(int,s.fraction(z))
        weights.append([(-1)**(d-1-i)*p**j*q**(d-j) for j in range(d+1)])
    for M in (2,4,8,16,32,64,128):
        samples = [rows(M+j)[r] for j in range(n+1)]
        if all(forward_positive([sum(a*b for a,b in zip(w,g)) for g in samples])
               for w in weights):
            break
    else:
        print("No tail certificate within threshold cap, r =",r,flush=True)
        continue
    for v in range(2,M):
        g = rows(v)[r]
        counts = sturm(g)
        if counts != (d,d,d):
            print("Investigate r,m =", (r,v), "gamma =", g, "Sturm =", counts,flush=True)
            raise SystemExit
    print("full r =", r, "ALL integer m >= 2;",
          "degree =", d, "tail threshold =", M, "prefix Sturm counts =", M-2,flush=True)
    if monotonic()-start > 210:
        break
```
