```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

def dual_chow(k, q, m, n):
    zero, one = q.ring.zero, q.ring.one

    @cache
    def gaussian(h, j):
        if j == 0 or j == h:
            return one
        return gaussian(h-1, j-1) + q**j * gaussian(h-1, j)

    types = sorted((t for t in product(range(k+1), range(3), range(3))
                    if t == (0,0,0) or t[1]+t[2]), key=sum)
    C, mob, H = {}, {}, {}
    for t in types:
        h, a, b = t
        C[t] = {}
        for s in types:
            j, c, e = s
            if j <= h and c <= a and e <= b:
                C[t][s] = (gaussian(h,j) * q**((h-j)*(c+e))
                           * (m if (a,c)==(2,1) else one)
                           * (n if (b,e)==(2,1) else one))
        # Rows are upper types; columns are lower types.
        # Incidence convolution is represented by reversed matrix multiplication.
        mob[t] = {t: one}
        for s in C[t]:
            if s != t:
                mob[t][s] = -sum((v*mob[u][s] for u,v in C[t].items()
                                  if u != t and s in mob[u]), zero)
        r = sum(t)
        if r == 0:
            H[t] = [one]
            continue
        ht = [zero]*r
        for s in C[t]:
            if s == t:
                continue
            d = r-sum(s)
            # chi^rev = mu^rev * zeta, then apply the interval sign.
            p = [zero]*(d+1)
            for u, v in C[t].items():
                if s in mob[u]:
                    i = sum(u)-sum(s)
                    p[i] = p[i] + (-1)**d * v * mob[u][s]
            assert sum(p, zero) == zero
            # Divide by x-1, then solve bar(kernel) H = -I in matrix order.
            coef = zero
            for i in range(d):
                coef = coef-p[i]
                for j, v in enumerate(H[s]):
                    ht[i+j] = ht[i+j] + coef*v
        assert ht == ht[::-1]
        H[t] = ht
    ht = H[k,2,2]
    d = len(ht)-1
    rem, gamma = ht[:], []
    for i in range(d//2+1):
        v = rem[i]
        gamma.append(v)
        for j in range(d-2*i+1):
            rem[i+j] = rem[i+j] - comb(d-2*i,j)*v
    assert not any(rem)
    return ht, gamma

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def subst(p, values):
    out = values[0]*0
    powers = [[v**i for i in range(1+max(e[j] for e in p))]
              for j,v in enumerate(values)]
    for es,c in p.items():
        term = int(c)
        for j,e in enumerate(es):
            term = term*powers[j][e]
        out = out+term
    return out

def stats(p):
    neg = [(e,int(v)) for e,v in p.items() if v < 0]
    return dict(terms=len(p), min_coeff=int(min(p.values())),
                constant=int(p.get((0,)*p.ring.ngens,0)),
                negative_terms=len(neg), first_negative=sorted(neg)[:1])

R,q,m,n = ring("q,m,n", sp.ZZ)
h6,g6 = dual_chow(2,q,m,n)
assert all(max(e[1] for e in p) <= 1 and max(e[2] for e in p) <= 1 for p in g6)
for vals in [(2,2,2),(5,2,5),(5,5,5)]:
    gv = [subst(p,vals) for p in g6]
    print("rank6", vals, "H", [subst(p,vals) for p in h6], "gamma", gv, "D", disc(gv))

# A positive-coefficient certificate on either domain covers all primes at once.
for name,vs in [("independent shifts",(2+q,2+m,2+n)),
                ("ordered m<=n<=q",(2+m+n+q,2+m,2+m+n))]:
    d6 = disc([subst(p,vs) for p in g6])
    print("D6", name, stats(d6), flush=True)
    if min(d6.values()) >= 0 and d6.get((0,0,0),0) > 0:
        break

S,z = ring("q", sp.ZZ)
h7,g7 = dual_chow(3,z,z+1,z+1)
print("rank7 gamma(q)", [str(sp.factor(p.as_expr())) for p in g7])
for v in [2,3,4]:
    gv = [subst(p,(v,)) for p in g7]
    print("rank7", v, "H", [subst(p,(v,)) for p in h7], "gamma", gv, "D", disc(gv))
D7 = disc(g7)
shift = subst(D7,(z+2,))
print("D7(q+2)", stats(shift), "degree", D7.degree(), flush=True)
if min(shift.values()) < 0 or shift.get((0,),0) <= 0:
    P = sp.Poly(D7.as_expr(), z.as_expr())
    print("D7 roots q>=2", P.intervals(inf=2, eps=sp.Rational(1,10000)))
```
