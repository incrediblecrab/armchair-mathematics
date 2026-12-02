```python
from itertools import product
from math import comb, prod

def box(ds):
    return product(*(range(d+1) for d in ds))

def calculator(r):
    def f(s):
        v = (0, 2, 4 if s == 12 else 3, 4, 4)[s.bit_count()]
        return v + (s & 3).bit_count() if r == 6 else 2*v
    c = tuple(f(1 << i) for i in range(4))
    assert all(f(s)+f(t) >= f(s|t)+f(s&t) for s in range(16) for t in range(16))
    def rank(a):
        return min(f(s)+sum(x for i,x in enumerate(a) if not s & (1<<i)) for s in range(16))
    R = {a:rank(a) for a in box(c)}
    P = sorted((h,a) for a,h in R.items() if all(
        x == c[i] or R[a[:i]+(x+1,)+a[i+1:]] > h for i,x in enumerate(a)))
    assert P[0] == (0,(0,)*4) and P[-1] == (r,c)
    rows = []
    for k,(h,a) in enumerate(P):
        row = []
        for j,(l,b) in enumerate(P[:k]):
            if all(y <= x for x,y in zip(a,b)):
                fixed = prod(comb(x,y) for i,(x,y) in enumerate(zip(a,b)) if x < c[i])
                factors = tuple((i,y) for i,(x,y) in enumerate(zip(a,b)) if x == c[i] and y < x)
                row.append((j,l,fixed,factors))
        rows.append(row)

    def calc(N, check=False):
        B = [[comb(n,j) for j in range(h)] for n,h in zip(N,c)]
        rowsN = [[(j,l,u*prod(B[i][t] for i,t in factors)) for j,l,u,factors in row] for row in rows]
        flags = []
        for (h,a),row in zip(P,rowsN):
            A = [1]+[0]*((1 << max(0,h-1))-1)
            for j,l,w in row:
                if l:
                    offset = 1 << (l-1)
                    for m,z in enumerate(flags[j]):
                        A[offset+m] += w*z
            flags.append(A)
        beta = flags[-1][:]
        for i in range(r-1):
            for m in range(len(beta)):
                if m & (1<<i):
                    beta[m] -= beta[m^(1<<i)]
        assert min(beta) >= 0
        g = [0]*((r+1)//2)
        for S in range(1<<(r-2)):
            if not S & (S<<1):
                g[S.bit_count()] += beta[(len(beta)-1)^S]
        if check:
            # Independent verification via Props. 4.6 and 4.7.
            for x in range(2,r+2):
                U = [1]
                for (h,_),row in zip(P[1:],rowsN[1:]):
                    U.append(-sum(w*U[j]*((x**(h-l+1)-1)//(x-1)) for j,l,w in row))
                H = (-1)**r*(U[-1]+sum(w*U[j]*x**(r-l) for j,l,w in rowsN[-1]))
                assert H == sum(v*x**i*(1+x)**(r-1-2*i) for i,v in enumerate(g))
        return tuple(g)
    return c,len(P),calc

def newton(values,ds):
    A = dict(values)
    for i,d in enumerate(ds):
        keys = sorted(A,key=lambda k:-k[i])
        for step in range(1,d+1):
            for k in keys:
                if k[i] >= step:
                    p = k[:i]+(k[i]-1,)+k[i+1:]
                    A[k] = tuple(x-y for x,y in zip(A[k],A[p]))
    return A

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

for r in (6,8):
    c,nprofiles,calc = calculator(r)
    ds = tuple(t-1 for t in c) if r==6 else (6,6)
    def sizes(k):
        return tuple(t+x for t,x in zip(c,k)) if r==6 else (4+k[0],)*2+(4+k[1],)*2
    zero = (0,)*len(ds)
    grid = {k:calc(sizes(k),k==zero) for k in box(ds)}
    C = {j:h for j,h in newton(grid,ds).items() if any(h)}
    def predict(k):
        out = [0]*len(grid[zero])
        for j,h in C.items():
            w = prod(comb(x,y) for x,y in zip(k,j))
            for i,v in enumerate(h):
                out[i] += w*v
        return tuple(out)
    extra = (7,11,5,17) if r==6 else (13,19)
    assert predict(extra) == calc(sizes(extra),True)
    mult = 2 if r==6 else 4
    dd = tuple(mult*d for d in ds)
    vals = {k:(disc(predict(k)),) for k in box(dd)}
    coeff = [v for (v,) in newton(vals,dd).values()]
    print("rank/profiles/grid/nonzero gamma Newton vectors",r,nprofiles,len(grid),len(C))
    for k in (zero,extra):
        print("N, gamma, discriminant",sizes(k),predict(k),disc(predict(k)))
    print("discriminant Newton degrees, negative/zero/positive counts, smallest positive",
          dd,(sum(v<0 for v in coeff),coeff.count(0),sum(v>0 for v in coeff)),
          min((v for v in coeff if v>0),default=None))
    print("minimum sampled discriminant and offset",min((v[0],k) for k,v in vals.items()),flush=True)
```
