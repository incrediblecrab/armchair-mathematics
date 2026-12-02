```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction

def indices(bounds):
    return product(*(range(d + 1) for d in bounds))

def profile_engine(r):
    def v(s):
        return (0, 2, 4 if s == 12 else 3, 4, 4)[s.bit_count()]
    f = [v(s) + (s & 3).bit_count() if r == 6 else 2*v(s) for s in range(16)]
    assert all(f[i] + f[j] >= f[i | j] + f[i & j] for i in range(16) for j in range(16))
    assert all(f[i] <= f[i | j] for i in range(16) for j in range(16))
    c = tuple(f[1 << i] for i in range(4))

    @cache
    def rk(a):
        return min(f[s] + sum(a[i] for i in range(4) if not (s >> i & 1))
                   for s in range(16))

    # Coordinate c[i] represents a full block. Capping there preserves rank:
    # in the minimum, adjoining i to S costs at most f({i}).
    P = sorted((rk(a), a) for a in indices(c)
               if all(a[i] == c[i] or rk(a[:i] + (a[i]+1,) + a[i+1:]) > rk(a)
                      for i in range(4)))
    assert P[0] == (0, (0,)*4) and P[-1] == (r, c)
    edges = []
    for k, (ra, a) in enumerate(P):
        row = []
        for j, (rb, b) in enumerate(P[:k]):
            if all(y <= x for x, y in zip(a, b)):
                assert rb < ra
                fixed = prod(comb(x, y) for i, (x, y) in enumerate(zip(a,b)) if x < c[i])
                variable = tuple((i,y) for i,(x,y) in enumerate(zip(a,b)) if x == c[i] and y < x)
                row.append((j, fixed, variable))
        edges.append(row)

    def gamma(N, verify=False):
        assert all(n >= h for n,h in zip(N,c))
        bn = [[comb(n,j) for j in range(h)] for n,h in zip(N,c)]
        rows = [[(j,w*prod(bn[i][k] for i,k in factors)) for j,w,factors in row] for row in edges]
        flags = []
        for (ra,a),row in zip(P, rows):
            F = [1] + [0]*((1 << max(0,ra-1))-1)
            for j,w in row:
                if j == 0:
                    continue
                bit = 1 << (P[j][0]-1)
                for mask,val in enumerate(flags[j]):
                    F[bit | mask] += w*val
            flags.append(F)
        beta = flags[-1][:]
        for i in range(r-1):
            bit = 1 << i
            for mask in range(len(beta)):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        assert min(beta) >= 0
        g = [0]*((r-1)//2+1)
        for S in range(1 << (r-2)):
            if not (S & (S << 1)):
                g[S.bit_count()] += beta[(len(beta)-1) ^ S]

        if verify:
            # Independent incidence-inverse check. Z[a,b] is the number of
            # b-flats below an a-flat. Put D=diag(x^rank), T=diag((-1)^rank).
            # The sign-twisted reverse kernel acts as T Z D Z^{-1} D^{-1} T.
            # Eliminating Z^{-1} from (xI-kernel)H=(x-1)I gives the recursion below.
            for x in range(2,r+2):
                u = [1]
                for k,row in enumerate(rows[1:],1):
                    u.append(-sum(w*u[j]*((x**(P[k][0]-P[j][0]+1)-1)//(x-1))
                                  for j,w in row))
                H = (-1)**r*(u[-1] + sum(w*x**(r-P[j][0])*u[j] for j,w in rows[-1]))
                assert H == sum(h*x**i*(1+x)**(r-1-2*i) for i,h in enumerate(g))
        return tuple(g)
    return c, len(P), gamma

def differences(values, bounds):
    A = dict(values)
    for i,d in enumerate(bounds):
        for step in range(1,d+1):
            for k in sorted(A, key=lambda k:k[i], reverse=True):
                if k[i] >= step:
                    p = k[:i] + (k[i]-1,) + k[i+1:]
                    A[k] = tuple(x-y for x,y in zip(A[k],A[p]))
    return A

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def separating_signs(C, d):
    zero = (0,)*len(next(iter(C)))
    tests = []
    for t in sorted({Fraction(n,q) for q in range(1,13) for n in range(1,180)},
                    key=lambda t:(t.denominator,t.numerator)):
        n,q = t.numerator,t.denominator
        p = [(-1)**i*n**(d-i)*q**i for i in range(d+1)]
        vals = [sum(a*b for a,b in zip(g,p)) for g in C.values() if any(g)]
        base = sum(a*b for a,b in zip(C[zero],p))
        for sign in (-1,1):
            if sign*base > 0 and all(sign*v >= 0 for v in vals):
                tests.append((t,sign,min(sign*v for v in vals),sign*base,max(sign*v for v in vals)))
    if d == 2:
        return next(([u] for u in tests if u[1] == -1), None)
    return next(([u,v] for u in tests if u[1] == 1
                 for v in tests if v[1] == -1 and u[0] < v[0]), None)

for r in (6,8):
    c,npf,gamma = profile_engine(r)
    bounds = tuple(v-1 for v in c) if r == 6 else (6,6)
    def sizes(k):
        return tuple(v+h for v,h in zip(c,k)) if r == 6 else (4+k[0],)*2+(4+k[1],)*2
    z = (0,)*len(bounds)
    grid = {k:gamma(sizes(k), verify=k==z) for k in indices(bounds)}
    C = differences(grid,bounds)
    nz = [(k,g) for k,g in C.items() if any(g)]
    def interp(k):
        g = [0]*len(grid[z])
        for j,h in nz:
            w = prod(comb(a,b) for a,b in zip(k,j))
            for i,v in enumerate(h):
                g[i] += w*v
        return tuple(g)
    extra = (7,11,5,17) if r == 6 else (13,19)
    assert interp(extra) == gamma(sizes(extra),verify=True)
    print("rank",r,"profiles",npf,"interpolation grid",len(grid),"nonzero Newton vectors",len(nz))
    print("base sizes",sizes(z),"gamma",grid[z],"discriminant",disc(grid[z]))
    print("off-grid sizes",sizes(extra),"gamma",interp(extra),"discriminant",disc(interp(extra)))
    deg = 2 if r == 6 else 4
    db = tuple(deg*d for d in bounds)
    dv = {k:(disc(interp(k)),) for k in indices(db)}
    D = differences(dv,db)
    vals = [a for (a,) in D.values()]
    print("discriminant Newton box",db,"negative/zero/positive",
          (sum(v<0 for v in vals),vals.count(0),sum(v>0 for v in vals)),
          "smallest positive",min((v for v in vals if v>0), default=None))
    neg = next(((sizes(k),interp(k),v) for k,(v,) in dv.items() if v<0),None)
    print("negative discriminant witness on expanded grid",neg)
    print("separators (t, sign, min signed nonzero-vector evaluation, signed base, max)",
          separating_signs(C,len(grid[z])-1))
```

