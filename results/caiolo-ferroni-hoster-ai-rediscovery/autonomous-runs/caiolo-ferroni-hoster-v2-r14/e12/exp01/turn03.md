```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb
from collections import Counter
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Extend the finite search to unbounded fields in ranks 5--8.
# Work in ZZ[u_1,...,u_m], q_i=2+u_i. A positive constant and
# nonnegative coefficients certify strict positivity on the whole orthant.
def symbolic_model(m, mixed):
    nvars = m if mixed else 1
    R, *us = ring(",".join("u"+str(i) for i in range(nvars)), ZZ)
    O, I = R.zero, R.one
    qs = tuple(u+2 for u in us) if mixed else (us[0]+2,)*m
    origin = (0,)*nvars

    @cache
    def gb(n, j, i):
        if j == 0 or j == n:
            return I
        return gb(n-1,j-1,i) + qs[i]**j*gb(n-1,j,i)

    @cache
    def strict(k, a):
        r = k+sum(a)
        rows = []
        for b in product(*(range(v+1) for v in a)):
            base = lift = I
            for i,(v,w) in enumerate(zip(a,b)):
                base = base*gb(v,w,i)
                lift = lift*qs[i]**w
            for t in range(k+1):
                d = t+sum(b)
                if d == r:
                    continue
                rows.append((t,b,d,base*gb(k,t,0)*lift**(k-t)))
        return rows

    @cache
    def mu(k,a,deleted):
        if k+sum(a) == 0:
            return I
        assert not deleted or any(a)
        val = O
        for t,b,d,n in strict(k,a):
            if deleted and t and not any(b):
                continue
            val = val-n*mu(t,b,deleted)
        return val

    @cache
    def H(k,a,deleted):
        r = k+sum(a)
        if r == 0:
            return (I,)
        h = [(-1)**r*mu(k,a,deleted)] + [O]*(r-1)
        # Thm 4.1, split at the penultimate flat. The upper interval
        # at the bottom is the entire model, not the undeleted model.
        for t,b,d,n in strict(k,a):
            c = r-d
            if c == 1 or (deleted and t and not any(b)):
                continue
            uppermu = (mu(k,a,deleted) if d == 0 else
                       mu(k-t,tuple(v-w for v,w in zip(a,b)),False))
            w = n*((-1)**c)*uppermu
            for j,hj in enumerate(H(t,b,deleted)):
                z = w*hj
                for l in range(1,c):
                    h[j+l] = h[j+l]+z
        assert h == h[::-1]
        return tuple(h)

    def gamma(h):
        L = len(h)-1
        g = list(h[:L//2+1])
        for i in range(len(g)):
            for j in range(i+1,len(g)):
                g[j] = g[j]-g[i]*comb(L-2*i,j-i)
        return g

    def disc(g):
        if len(g) == 3:
            a,b,c = g
            return b*b-4*a*c
        a,b,c,d = g
        return (b*b*c*c-4*a*c**3-4*d*b**3-27*(a*d)**2
                +18*(a*d)*(b*c))

    def positive(p):
        return p.get(origin,0)>0 and all(v>=0 for v in p.values())

    return H,gamma,disc,positive,origin

counts = Counter()
fail = []
ratio_stats = Counter()
delta_stats = Counter()
largest = None
for m in (2,3):
    for mixed in (True,False):
        H,gamma,disc,positive,origin = symbolic_model(m,mixed)
        for r in range(5,9):
            for k in ((1,) if mixed else range(2,r-m+1)):
                for a in combinations_with_replacement(range(1,r-k+1),m):
                    if sum(a) != r-k:
                        continue
                    key=(r,k,a)
                    gs = []
                    for deleted in (False,True):
                        g=gamma(H(k,a,deleted))
                        D=disc(g)
                        gs.append(g)
                        ok = all(positive(f) for f in g) and positive(D)
                        counts[r,deleted,ok] += 1
                        if not ok:
                            fail.append((key,deleted,[positive(f) for f in g],
                                         D.get(origin,0),min(D.values())))
                        rec=(len(D),key,deleted,D.get(origin,0),min(D.values()))
                        if largest is None or rec[:1]>largest[:1]:
                            largest=rec
                        if r==5:
                            A,B,C=g
                            for h in (8,9,10,11,12):
                                ratio_stats[deleted,h,positive(B*B-h*A*C)] += 1
                    if r==5:
                        A,B,C=gs[0]
                        a0,b0,c0=gs[1]
                        diff=B*B*(a0*c0)-b0*b0*(A*C)
                        delta_stats[positive(diff)] += 1
                        print("rank5",key,"strongest tested strict deleted bound B^2/(AC) >",
                              max((h for h in (4,8,9,10,11,12)
                                   if positive(b0*b0-h*a0*c0)),default=None),
                              "deletion strictly lowers ratio:",positive(diff),flush=True)
        print("done",m,"independent fields" if mixed else "common field, core >=2",
              "failures so far",len(fail),flush=True)
print("symbolic counts (rank, deleted, passed):",sorted(counts.items()))
print("failed orthant certificates (NOT root deficits):",fail)
print("largest discriminant (number of monomials, case, deleted, constant, min nonzero coeff):",largest)
print("strict rank5 bound counts (deleted, h, passed):",sorted(ratio_stats.items()))
print("rank5 deletion strictly lowers ratio, orthant certificate counts:",dict(delta_stats))
```
