```python
from functools import cache
from math import comb, factorial, gcd
import sympy as sp

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def wing(lo, hi, h, k, q):
    if lo > hi:
        return 0
    if lo:
        return gaussian(k-1, h-1, q)
    if hi:
        return q**h * gaussian(k-1, h, q)
    return gaussian(k, h, q)

@cache
def gamma(A, B, q, t, delete):
    r = A+B-1
    types = sorted((i+j-e, e, i, j)
                   for e in (0, 1)
                   for i in range(e, A+e) for j in range(e, B+e)
                   if not (delete and (e,i,j) == (1,1,1)))
    flags = {}
    for K, E, I, J in types:
        f = [1] + [0]*((1 << max(K-1, 0))-1)
        for (k,e,i,j), lower in flags.items():
            if not 0 < k < K:
                continue
            w = wing(e,E,i,I,q) * wing(e,E,j,J,t)
            if w:
                bit = 1 << (k-1)
                for m, z in enumerate(lower):
                    f[bit+m] += w*z
        flags[K,E,I,J] = f
    h = flags[r,1,A,B][:]
    for i in range(r-1):
        for m in range(1 << (r-1)):
            if m & (1 << i):
                h[m] -= h[m ^ (1 << i)]
    full = (1 << (r-1))-1
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[full ^ S]
    assert g[0] == (q**comb(A,2)*t**comb(B,2)
                    - delete*q**comb(A-1,2)*t**comb(B-1,2))
    return tuple(g)

def disc(g):
    c,b,a = g[:3]
    if len(g) == 3:
        return b*b - 4*a*c
    d = g[3]
    return a*a*b*b - 4*d*b**3 - 4*c*a**3 - 27*d*d*c*c + 18*d*a*b*c

def sign(x):
    return int(x > 0) - int(x < 0)

print("First slice: (4,4), deleted, q=2, t=3^m")
for m in range(1,13):
    g = gamma(4,4,2,3**m,True)
    D = disc(g)
    print("m,Disc sign:", m, sign(D), ("gamma,Disc",g,D) if m == 1 or D <= 0 else "")

# Convert values at 0,1,...,n into ordinary integer power coefficients.
def power_coeff(values):
    dif = list(values)
    basis = [1]
    result = [0]*len(dif)
    for k in range(len(values)):
        a, rem = divmod(dif[0], factorial(k))
        assert not rem
        for i,b in enumerate(basis):
            result[i] += a*b
        basis = [x-k*y for x,y in zip([0]+basis, basis+[0])]
        dif = [y-x for x,y in zip(dif,dif[1:])]
    return result

u,v = sp.symbols("u v")
for A,B in [(4,4),(3,4),(3,5)]:
    for delete in (True,False):
        # A wing step from k down to h has degree <= h(k-h)
        # <= binom(k,2)-binom(h,2), even at a sign change.
        # Thus this grid suffices for exact bivariate gamma interpolation.
        na,nb = comb(A,2),comb(B,2)
        grid = [[gamma(A,B,2+i,2+j,delete) for j in range(nb+1)]
                for i in range(na+1)]
        polys = []
        for s in range(len(grid[0][0])):
            rows = [power_coeff([g[s] for g in row]) for row in grid]
            data = {}
            for j in range(nb+1):
                for i,z in enumerate(power_coeff([row[j] for row in rows])):
                    if z:
                        data[i,j] = z
            polys.append(sp.Poly.from_dict(data,(u,v),domain=sp.ZZ))
        for q,t in [(2,3),(3,2),(13,19),(23,11)]:
            assert tuple(int(p.eval({u:q-2,v:t-2})) for p in polys) == gamma(A,B,q,t,delete)
        D = disc(polys)
        terms = D.terms()
        neg = [(ij,z) for ij,z in terms if z < 0]
        slice_coeff = [z for (i,j),z in terms if i == 0]
        g22 = grid[0][0]
        print("dims,delete:",(A,B),delete,
              "gamma(2,2):",g22,"Disc(2,2):",disc(g22),
              "bidegree:",D.degree_list(),"nonzero coeffs:",len(terms),
              "negative coeffs:",len(neg),"q=2 negative coeffs:",sum(1 for z in slice_coeff if z<0),
              "min gamma coeff in shifted polynomials:",min(min(p.coeffs()) for p in polys),
              flush=True)
        if neg:
            print("first negative monomials:",neg[:3])
            for q in (2,3,4,5,7,8,9,16,31,64,127,1024,65536):
                for t in (2,3,4,5,7,8,9,16,31,64,127,1024,65536):
                    g = gamma(A,B,q,t,delete)
                    if disc(g)<0:
                        print("COUNTEREXAMPLE dims,q,t,delete,gamma,Disc:",A,B,q,t,delete,g,disc(g))
                        break
                else:
                    continue
                break
```
