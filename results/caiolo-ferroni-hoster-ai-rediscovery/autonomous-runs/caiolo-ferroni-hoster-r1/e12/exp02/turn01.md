```python
from functools import cache
from itertools import accumulate, product
from math import comb, factorial
import sympy as sp

x, z = sp.symbols("x z")

@cache
def gb(q, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

def gamma(q, dim, jdim, up):
    # State (i,Y): i outside dimensions, patch flat Y.
    # Solve A H* = Z(-x) in its top column, with
    # A[F,D] = (-1)^h (1+x+...+x^h) for each actual extension.
    outside = {(i,l,j): gb(q,5-i,l)*q**((2-j)*l)
               for i in range(6) for l in range(6-i) for j in range(3)}
    P = {}
    for i in reversed(range(6)):
        for y in reversed(range(len(dim))):
            d = 9-i-dim[y]
            if not d:
                P[i,y] = [1]
                continue
            diff = [0]*(d+2)
            for v, n in up[y]:
                for l in range(6-i):
                    h = l+dim[v]-dim[y]
                    if not h:
                        continue
                    w = n*outside[i,l,jdim[v]]*(1 if h%2 else -1)
                    for a, coeff in enumerate(P[i+l,v]):
                        val = w*coeff
                        diff[a] += val
                        diff[a+h+1] -= val
            poly = list(accumulate(diff[:d+1]))
            poly[d] += (-1)**d
            assert poly.pop() == 0 and poly == poly[::-1]
            P[i,y] = poly
    rem = P[0,0][:]
    g = []
    for a in range(5):
        c = rem[a]
        g.append(c)
        for t in range(9-2*a):
            rem[a+t] -= c*comb(8-2*a,t)
    assert not any(rem)
    return tuple(g)

@cache
def generic(q,k):
    assert k >= 4
    Y = sorted(((j,b,c) for j in range(3) for b in range(3)
                for c in range(4-j-b)), key=sum)
    Y.append((2,2,k))
    dim = [sum(v) for v in Y[:-1]] + [4]
    up = []
    for j,b,c in Y:
        up.append([(v,gb(q,2-j,J-j)*gb(q,2-b,B-b)*comb(k-c,C-c))
                   for v,(J,B,C) in enumerate(Y) if J>=j and B>=b and C>=c])
    return gamma(q,dim,[j for j,b,c in Y],up)

def structured(u):
    q = 5
    lines = [(1,t) for t in range(q)] + [(0,1)]
    T = {(a,b,0,0) for a,b in lines}
    E = sorted(T | {(0,0,a,b) for a,b in lines}
               | {(a,b,a,b) for a,b in lines}
               | {(a,b,-b%q,(a+u*b)%q) for a,b in lines})
    tm = sum(1<<n for n,v in enumerate(E) if v in T)
    # Intersections of ambient hyperplanes restricted to E give all patch flats.
    flats = {(1<<len(E))-1}
    for v in product(range(q),repeat=4):
        if next((a for a in v if a),0) != 1:
            continue
        cut = sum(1<<n for n,w in enumerate(E)
                  if sum(a*b for a,b in zip(v,w))%q == 0)
        flats.update([f & cut for f in flats])
    Y = sorted(flats,key=lambda f:(f.bit_count(),f))
    dim, up = [], []
    for n,f in enumerate(Y):
        dim.append(1+max((dim[v] for v in range(n) if Y[v]&f == Y[v]),default=-1))
        up.append([(v,1) for v in range(n,len(Y)) if Y[v]&f == f])
    jdim = [{0:0,1:1,6:2}[(f&tm).bit_count()] for f in Y]
    assert dim[-1] == 4
    return [dim.count(a) for a in range(5)], gamma(q,dim,jdim,up)

def counts(g):
    G = sp.Poly.from_list(list(reversed(g)),x,domain=sp.QQ)
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    cert = []
    for f,m in G.sqf_list()[1]:
        seq = f.sturm()
        left = variations([sp.sign(s.LC())*(-1)**s.degree() for s in seq])
        right = variations([sp.sign(s.eval(0)) for s in seq])
        cert.append((f.degree(),m,left,right))
    return cert

for p in (1,2,3):
    g = generic(4,4**p)
    print("generic q=4 p=",p,"gamma ascending",g,
          "Sturm (factor degree,multiplicity,V(-inf),V(0))",counts(g),flush=True)
for u in (0,1,2):
    sizes,g = structured(u)
    print("graphs q=5 u=",u,"patch flat counts",sizes,
          "gamma ascending",g,"Sturm",counts(g),flush=True)

# For fixed p the degree in q is at most 21+1+3p:
# the A- and B-flags have degrees at most those of complete flags,
# and at most three labelled generic points appear before patch saturation.
# Six clears the factorial denominators of their nested subset counts.
Z = sp.Poly(z,z,domain=sp.ZZ)
def fit(vals):
    dif = [6*a for a in vals]
    basis, poly = Z**0, 0*Z
    for d in range(len(vals)):
        a,r = divmod(dif[0],factorial(d))
        assert not r
        poly += a*basis
        basis *= Z-d
        dif = [b-a for a,b in zip(dif,dif[1:])]
    return poly

def signstats(f):
    cs = f.all_coeffs()
    return (f.degree(), sum(c<0 for c in cs), sum(c==0 for c in cs),
            int(sp.sign(f.eval(0))))

for p in (1,2,3):
    D = 22+3*p
    samples = [generic(q,q**p) for q in range(4,5+D)]
    polys = [fit(col) for col in zip(*samples)]
    for q in (D+5,128):
        assert [f.eval(q-4) for f in polys] == [6*c for c in generic(q,q**p)]
    e,d,c,b,a = polys
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc27 = 4*I**3-J**2
    print("p=",p,"degrees of gamma coefficients",[f.degree() for f in polys],
          "q=4+z: (degree,negative coefficients,zero coefficients,sign at z=0)",
          "constant",signstats(e),"leading",signstats(a),
          "27*discriminant of 6G",signstats(disc27),flush=True)
```
