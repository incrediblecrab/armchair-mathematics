```python
from functools import cache
from itertools import accumulate, product
from math import comb
from fractions import Fraction

def gamma(H):
    p = len(H) - 1
    rem = list(H)
    g = []
    for k in range(p // 2 + 1):
        c = rem[k]
        g.append(c)
        for t in range(p - 2*k + 1):
            rem[k+t] -= c * comb(p - 2*k, t)
    assert not any(rem)
    return tuple(g)

@cache
def single(n, h):
    # a,b count selected dual elements on/off the sole primal long line.
    m = n - h
    def rank(a, b):
        u, v = h-a, m-b
        primal = min(3, u+v) if v else min(2, u)
        return a+b-3+primal
    F = {}
    for a, b in product(range(h+1), range(m+1)):
        r = rank(a, b)
        if (a < h and rank(a+1, b) == r) or (b < m and rank(a, b+1) == r):
            continue
        if (a, b) == (0, 0):
            F[a,b] = (0, (1,))
            continue
        top = (a,b) == (h,m)
        # Prop. 4.6 uses 1+...+x^gap. At the top, Prop. 4.7
        # cancels the last monomial to give H directly.
        degree = r - int(top)
        diff = [0] * (degree+2)
        for (c,e), (ry, poly) in F.items():
            if c > a or e > b:
                continue
            gap = r-ry
            assert gap > 0
            w = (1 if gap % 2 else -1) * comb(a,c)*comb(b,e)
            width = gap + 1 - int(top)
            for k, v in enumerate(poly):
                diff[k] += w*v
                diff[k+width] -= w*v
        P = tuple(accumulate(diff))[:-1]
        assert P == P[::-1]
        if top:
            g = gamma(P)
            assert g[0] == comb(n-1,3) - comb(h,3)
            return g
        F[a,b] = (r,P)
    raise AssertionError("top missing")

@cache
def euler(n):
    if n == 0:
        return (1,)
    A = euler(n-1)
    return tuple((k+1)*(A[k] if k<len(A) else 0)
                 + (n-k)*(A[k-1] if k else 0) for k in range(n))

def uniform_check(n):
    r = n-3
    H = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for k, c in enumerate(euler(j)):
            for t in range(1,r-j):
                H[k+t] += w*c
    return gamma(H)

def scaled(g, z):
    a,b = z.numerator,z.denominator
    v, bp = g[-1], 1
    for c in reversed(g[:-1]):
        bp *= b
        v = v*a+c*bp
    return v

def cuts(polys):
    d = len(polys[0])-1
    assert all(len(g)==d+1 and g[-1]>0 and g[0]>0 for g in polys)
    for subdivisions in (1, 8, 64):
        out = []
        for e in range(-48, 12):
            for k in range(subdivisions, 2*subdivisions):
                z = -(Fraction(2)**e)*Fraction(k,subdivisions)
                sign = (-1)**(len(out)+1)
                if all(sign*scaled(g,z)>0 for g in polys):
                    out.append(z)
                    if len(out)==d-1:
                        return out
    return None

tot = 0
for q in (5,7):
    count = 0
    for s in range(q):
        n = 4*q-s
        U = single(n,0)
        assert U == uniform_check(n)
        d = len(U)-1
        def delta(h):
            V = single(n,h) if h>=3 else U
            return tuple(v-u for v,u in zip(V,U))
        D3,D4 = delta(3),delta(4)
        assert tuple(-c for c in D3) == gamma(euler(n-3))
        rows = [delta(q)]*3 + [delta(q-s)]
        B = tuple(u+sum(col) for u,col in zip(U,zip(*rows)))
        I,J = q*(q-s),q*s
        def profile(i,j):
            return tuple(b+i*x+j*y for b,x,y in zip(B,D4,D3))
        corners = list(dict.fromkeys(profile(i,j) for i,j in product((0,I),(0,J))))
        assert all(min(g)>0 for g in corners)
        sep = cuts(corners)
        cases = (I+1)*(J+1)
        count += cases
        print("q,s,n,d,cases", (q,s,n,d,cases),
              "g0 empty/full", (B[0],profile(I,J)[0]),
              "D4 strictly negative", max(D4)<0,
              "cuts from 0 outward", None if sep is None else [str(z) for z in sep],
              flush=True)
        if (q,s)==(5,4):
            print("checkpoint fully selected gamma:", profile(I,J))
        if sep is None:
            print("uncertified rectangle: B,D4,D3 =", B,D4,D3,flush=True)
    tot += count
    print("q, count profiles, labeled selections", q,count,q*(2**(q*q)))
print("total profiles",tot)
```
