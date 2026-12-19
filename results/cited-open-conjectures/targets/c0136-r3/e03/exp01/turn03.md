```python
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from math import factorial, prod
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

def compositions(h, m):
    if m == 1:
        yield (h,)
    else:
        for i in range(h+1):
            for tail in compositions(h-i, m-1):
                yield (i,) + tail

def vp(t, p):
    assert t
    v = 0
    while t % p == 0:
        t //= p
        v += 1
    return v

def valuation(c, p):
    return vp(int(c.numerator), p) - vp(int(c.denominator), p)

def check_buryak(n, G):
    R, *gens = ring(",".join([f"a{i}" for i in range(n)] +
                             [f"x{i}" for i in range(n)]), QQ)
    a, x = gens[:n], gens[n:]
    D = {(i,j): a[i]*x[j] - a[j]*x[i]
         for i in range(n) for j in range(n) if i != j}
    s = sum(x, R.zero)
    # The first edge cancels inside each summand against the first zeta.
    H = prod((D[i,j] for i,j in combinations(range(1,n),2)), start=R.one)
    numer = [R.zero for _ in range(G+1)]
    for tail in permutations(range(1,n)):
        order = (0,) + tail
        edges = prod((D[i,j] for i,j in zip(tail,tail[1:])), start=R.one)
        pref = H.exquo(edges) * prod((x[i] for i in order[1:-1]), start=R.one)
        B = [sum((D[i,j] for i in order[:t]), R.zero)
             for t,j in enumerate(order) if t]
        for h in range(G+1):
            for ds in compositions(h,n-1):
                term = pref
                for j,(b,d) in enumerate(zip(B,ds)):
                    term = term * b**(2*d + int(j != 0))
                den = 4**h * prod(factorial(2*d+1) for d in ds)
                numer[h] += term * QQ(1,den)
    moments = []
    for h,N in enumerate(numer):
        P = N.exquo(H)  # Exact multivariate division, with no specialization.
        M = R.zero
        for mon,c in P.items():
            A,X = mon[:n],mon[n:]
            assert (sum(A),sum(X)) == (2*h,2*h+n-2)
            for p in (5,7):
                assert valuation(c,p) >= -(2*h//(p-1))
            if all(e%2 == 0 for e in A):
                m = (0,)*n + tuple(b+e//2 for b,e in zip(X,A))
                mult = (-1)**h * prod(prod(range(e-1,0,-2)) for e in A)
                M += R.from_dict({m:c*mult})
        moments.append(M)
    for g in range(1,G+1):
        numerator = sum((moments[g-c] * s**(3*c) * QQ(1,24**c*factorial(c))
                         for c in range(g+1)), R.zero)
        F = numerator.exquo(s)
        assert all(sum(mon[n:]) == 3*g+n-3 for mon in F)
        mins = tuple(min(valuation(z,p) for z in F.values()) for p in (5,7))
        assert all(v >= -(2*g//(p-1)) for v,p in zip(mins,(5,7)))
        if (n,g) == (2,2):
            assert F[(0,)*n+(2,3)] == QQ(29,5760)
        if (n,g) == (3,2):
            assert F[(0,)*n+(2,2,2)] == QQ(7,240)
        print("n,g,number of coefficients,min valuations at 5 and 7:",
              n,g,len(F),mins,flush=True)

for n,G in ((2,4),(3,3),(4,2)):
    check_buryak(n,G)

for p,ds,z in (
    (5,(2,)*11+(53,),Fraction(34604854595000535384042637,
                               21588545411419393908929224035532800000000000)),
    (7,(3,)*7+(50,),Fraction(4631805221679204977743019537,
                             23132067346139361125046638165397229094830080000000))):
    k = 44//(p-1)
    assert min(ds)>=2 and sum(ds)==63+len(ds)
    u = p**k*z
    print("genus 22: p, valuation, scaled residue:",p,valuation(z,p),
          u.numerator*pow(u.denominator,-1,p)%p,flush=True)
```
