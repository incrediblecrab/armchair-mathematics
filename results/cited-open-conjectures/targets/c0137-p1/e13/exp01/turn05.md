```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd, prod
import sympy as sp

x = sp.Symbol("x")
B = 341
# Five distinct primes force phi >= 480. With at most four, t/phi(t) <= 210/48.
assert prod(p-1 for p in (2,3,5,7,11)) > B
N = (210*B)//48
phi = list(range(N+1))
for p in range(2,N+1):
    if phi[p] == p:
        for t in range(p,N+1,p):
            phi[t] -= phi[t]//p

indices = sorted((t for t in range(1,N+1) if phi[t] <= B),
                 key=lambda t: (phi[t],t))
P = {t: sp.Poly(sp.cyclotomic_poly(t,x,polys=True),x,domain=sp.ZZ)
     for t in indices}
v2 = {t:int(f.eval(2)) for t,f in P.items()}
v3 = {t:int(f.eval(3)) for t,f in P.items()}
groups = {}
for t in indices:
    if t > 1:
        groups.setdefault(phi[t],[]).append(t)

counts = Counter()
decics = []
even_degrees = Counter()
digest = sha256()
for D,ts in sorted(groups.items()):
    for n,m in combinations(ts,2):
        counts["pairs"] += 1
        S = P[n]+P[m]
        T = S
        C = sp.Poly(1,x,domain=sp.ZZ)
        factors = []
        a,b = v2[n]+v2[m], v3[n]+v3[m]
        for j in indices:
            if phi[j] > T.degree():
                break
            if a%v2[j] or b%v3[j]:
                continue
            e = 0
            while T.degree() >= phi[j]:
                q,r = T.div(P[j],auto=False)
                if not r.is_zero:
                    break
                T = q
                a //= v2[j]
                b //= v3[j]
                C *= P[j]
                e += 1
            if e:
                factors.append((j,e))
        assert C*T == S and T.eval(2) == a and T.eval(3) == b
        c,F = T.primitive()
        assert c in (1,2) and T.LC() == 2
        if T.degree() == 0:
            assert T == sp.Poly(2,x,domain=sp.ZZ)
            counts["remainder 2"] += 1
        if c == 2:
            counts["content 2"] += 1
            assert m == 2*n and n%2 == 1
            cs = F.all_coeffs()
            assert cs == cs[::-1] and not any(cs[1::2])
            assert F.degree()%4 == 0
            even_degrees[int(F.degree())] += 1
        if T.degree() == 10:
            irreducible = F.is_irreducible
            assert irreducible and not F.is_cyclotomic
            decics.append((D,n,m,int(c),tuple(factors),tuple(map(int,F.all_coeffs()))))
        counts["with cyclotomic factors"] += bool(factors)
        counts["with repeated cyclotomics"] += any(e>1 for j,e in factors)
        digest.update((f"{D},{n},{m},{c},{T.degree()}:" +
                       ",".join(f"{j}^{e}" for j,e in factors)+"\n").encode())
print("small-D exact stripping:",dict(counts))
print("content-2 remainder degrees:",sorted(even_degrees.items()))
print("degree-10 remainders by (content, primitive leading coefficient):",
      dict(Counter((z[3],z[5][0]) for z in decics)))
print("stripping table SHA256:",digest.hexdigest())

# Distinguish a monic integral divisor from a monic *rational normalization*
# of a primitive nonmonic polynomial. Neither a scalar nor a cyclotomic
# factor is a split of the non-cyclotomic part.
if decics:
    row = next((z for z in decics if z[1:3]==(13,21)),decics[0])
    D,n,m,c,factors,cs = row
    print("sample degree-10 remainder: D,n,m,content,cyclotomic indices/exponents,"
          " primitive descending coefficients:",row)
    for p in sp.primerange(3,500):
        f = sp.Poly.from_list(cs,gens=x,modulus=p).monic()
        if f.is_irreducible:
            X = sp.Poly(x,x,modulus=p)
            def frob(k):
                h = X
                for _ in range(k):
                    h = pow(h,int(p),f)
                return h
            assert frob(10) == X
            assert all(sp.gcd(f,frob(k)-X).degree()==0 for k in (2,5))
            print("irreducibility witness prime:",p,
                  "x^(p^2), x^(p^5) mod f (descending, mod p):",
                  [tuple(int(z)%p for z in frob(k).all_coeffs()) for k in (2,5)])
            break
print("irreducible remainders that are associates of monic integral decics:",
      [r for r in decics if r[5][0]==1])

# Check the analytic handoffs without decimal logarithms.
assert prod(p-1 for p in (2,3,5,7,11,13,17)) == 92160
assert prod(p-1 for p in (2,3,5,7,11,13,17,19)) > 101**3
assert 33**3 - 33*25**2 - 25**3 < 0 and 33**5 > 4*25**5
print("primorial interval coverage and Smyth comparison verified")
```
