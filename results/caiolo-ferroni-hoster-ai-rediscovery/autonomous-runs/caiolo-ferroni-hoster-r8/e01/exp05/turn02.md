```python
from itertools import product
from functools import cache
from math import comb, factorial, prod
from sympy import Matrix

def family(r):
    k, ordinary, exceptional = (3, 5, 6) if r == 7 else (4, 6, 8)
    g = [0 if j == 0 else k if j.bit_count() == 1 else exceptional if j == 12
         else ordinary if j.bit_count() == 2 else r for j in range(16)]
    assert all(g[i] + g[j] >= g[i | j] + g[i & j] and
               (i & j != i or g[i] <= g[j]) for i in range(16) for j in range(16))

    @cache
    def rk(t):
        return min(g[j] + sum(t[i] for i in range(4) if not j & (1 << i))
                   for j in range(16))

    types = sorted((t for t in product(range(k+1), repeat=4)
                    if all(v == k or rk(t[:i]+(v+1,)+t[i+1:]) > rk(t)
                           for i,v in enumerate(t))), key=rk)
    idx = {t:i for i,t in enumerate(types)}
    edges = [[] for _ in types]
    for i,t in enumerate(types):
        for s in product(*(range(v+1) for v in t)):
            if s == t or s not in idx:
                continue
            fixed = prod(comb(v,u) for u,v in zip(s,t) if v < k)
            variable = tuple((j,u) for j,(u,v) in enumerate(zip(s,t)) if 0 < u < v == k)
            edges[i].append((idx[s], rk(t)-rk(s), fixed, variable))

    @cache
    def solve(sizes):
        choices = {(i,j):comb(n,j) for i,n in enumerate(sizes) for j in range(1,k)}
        F = [[1]]
        for t,row in zip(types[1:], edges[1:]):
            h = rk(t)
            mass = [[0]*(h-d+1) for d in range(h+1)]
            for s,d,w,variable in row:
                for a in variable:
                    w *= choices[a]
                z = mass[d]
                for j,v in enumerate(F[s]):
                    z[j] += w*v
            f = [0]*(h+1)
            for d in range(1,h+1):
                sign = 1 if d % 2 else -1
                for j,v in enumerate(mass[d]):
                    for b in range(j,j+d+1):
                        f[b] += sign*v
            F.append(f)
        H = F[-1].copy()
        for d in range(1,r+1):
            for j,v in enumerate(mass[d]):
                H[j+d] += (-1)**d*v
        assert H.pop() == 0 and H == H[::-1]
        a = []
        for i in range(4):
            a.append(H[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(a)))
        assert all(H[i] == sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(a)
                               if 0 <= i-j <= r-1-2*j) for i in range(r))
        return tuple(a)

    return solve, k

def transform(A, M, k):
    for axis in range(4):
        A = {u:tuple(sum(M[u[axis]][s] * A[u[:axis]+(s,)+u[axis+1:]][j]
                         for s in range(k)) for j in range(4)) for u in A}
    return A

def multiply(p,q):
    out = {}
    for i,a in p.items():
        for j,b in q.items():
            out[i+j] = out.get(i+j,0) + a*b
    return {i:a for i,a in out.items() if a}

def discriminant_polynomial(P):
    a,b,c,d = P
    m = multiply
    bc,ad,b2,c2 = m(b,c),m(a,d),m(b,b),m(c,c)
    out = {}
    for w,p in [(1,m(bc,bc)),(-4,m(m(a,c),c2)),(-4,m(b2,m(b,d))),
                (-27,m(ad,ad)),(18,m(ad,bc))]:
        for i,v in p.items():
            out[i] = out.get(i,0)+w*v
    return {i:a for i,a in out.items() if a}

for r in (7,8):
    solve,k = family(r)
    grid = list(product(range(k), repeat=4))
    zero = (0,)*4
    def sizes(u):
        return tuple(k+i for i in sorted(u[:2])+sorted(u[2:]))
    A = {u:solve(sizes(u)) for u in grid}
    print("rank",r,"four independently variable sizes; grid:",len(A),
          "distinct symmetry representatives:",solve.cache_info().currsize,flush=True)

    # In the binomial basis the coefficients are mixed forward differences.
    N = [[(-1)**(i-j)*comb(i,j) if j <= i else 0 for j in range(k)] for i in range(k)]
    C = transform(A,N,k)
    for u in [(k+1,2*k,3*k+1,k+3),(0,21,0,13)]:
        got = tuple(sum(v[j]*prod(comb(n,i) for n,i in zip(u,e))
                        for e,v in C.items()) for j in range(4))
        assert got == solve(sizes(u))
    # Coefficient-wise signs can give shorter certificates than a discriminant.
    # "leading" is [y^3]R; the other labels specify evaluations y=-t.
    for t in [None,0,1,2,5,9]:
        vals = {u:(v[0] if t is None else sum(b*(-t)**(3-j) for j,b in enumerate(v)))
                for u,v in C.items()}
        nz = [v for v in vals.values() if v]
        print("Newton", "leading" if t is None else f"R(-{t})",
              "base",vals[zero],"negative/positive",sum(v<0 for v in nz),
              sum(v>0 for v in nz),"min nonzero magnitude",min(map(abs,nz)))

    # Independent orthant certificate, valid even for nonnegative real shifts.
    f = factorial(k-1)
    L = f*Matrix([[j**i for i in range(k)] for j in range(k)]).inv()
    assert all(v.is_Integer for v in L)
    M = [[int(L[i,j]) for j in range(k)] for i in range(k)]
    T = transform(A,M,k)
    radix = 4*(k-1)+1  # multiplying four factors cannot carry between exponent digits
    P = [{sum(i*radix**j for j,i in enumerate(u)):v[h]
          for u,v in T.items() if v[h]} for h in range(4)]
    D = discriminant_polynomial(P)
    a,b,c,d = A[zero]
    base_disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    assert D[0] == f**16 * base_disc
    print("base cubic",A[zero],"base discriminant",base_disc)
    print("full discriminant: scale",f**16,"nonzero monomials",len(D),
          "negative",sum(v<0 for v in D.values()),"minimum nonzero",min(D.values()),
          "constant",D[0],flush=True)
```
