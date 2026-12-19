```python
from importlib.util import find_spec
from shutil import which
from math import gcd
from mpmath import iv

print("lattice backends:", {s: bool(find_spec(s)) for s in ("fpylll", "flint", "cypari2", "z3", "gmpy2")})
print("executables:", {s: which(s) for s in ("fplll", "gp", "flatter")})
iv.dps = 45
T = 8190
periods = [79,81,83,85,87,88,89,91,92,93,94,95,96]
for m in periods:
    chord = [iv.mpf(0)] + [2*iv.sin(iv.pi*j/m) for j in range(1, m//2+1)]
    def c(j):
        j %= m
        return chord[min(j,m-j)]
    # Only the surviving leading orbit is possible. Repeatedly eliminate
    # any other orbit whose own conjugate product is forced below one.
    lead = (m-1)//2
    orb = {}
    for j in range(1,m):
        orb.setdefault(gcd(j,m),[]).append(j)
    poss = {g for g,v in orb.items() if max(min(j,m-j) for j in v)<=lead}
    while True:
        S = sorted((j for g in poss for j in orb[g]), key=lambda j:(-min(j,m-j),j))
        top,tail = S[:4], S[4:]
        bounds = {}
        for i in top:
            roots = [j for j in top if i!=j]
            den = iv.mpf(1)
            for j in roots:
                den *= c(i-j)
            V = iv.mpf(0)
            for s in tail:
                a = iv.mpf(1)
                for j in roots:
                    a *= c(s-j)
                V += ((a/den)*(c(s)/c(i))**T)**2
            bounds[i] = iv.mpf(m)/2*iv.sqrt(V)
        eliminate = []
        for g in poss:
            small = sorted((bounds[i] for i in top if gcd(i,m)==g),key=lambda x:float(x.b))
            d = len(orb[g])
            prod = iv.mpf(1)
            for k,x in enumerate(small,1):
                prod *= x
                rem = d-k
                norm = prod*((iv.mpf(m*m)/(4*rem))**(iv.mpf(rem)/2) if rem else 1)
                if norm.b<1:
                    eliminate.append(g)
                    break
        if not eliminate:
            print(m, "remaining gcd classes", sorted(poss), "top |A_i| upper bounds",
                  [(i,float(bounds[i].b)) for i in top])
            break
        poss.difference_update(eliminate)
        if gcd(m,lead) not in poss:
            print(m, "excluded by iterated norm")
            break
```
