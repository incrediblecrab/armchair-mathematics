```python
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

# Independently reconstruct presentations up to the largest term found by Pell.
cap = 6436343
base = {2, 3, 5, 7, 23}
primes = [p for p in range(2, 504)
          if all(p % j for j in range(2, isqrt(p) + 1))]

def factor(z):
    f = {}
    for t in primes:
        while z % t == 0:
            f[t] = f.get(t, 0) + 1
            z //= t
        if z == 1:
            return f
    return None

rows = {}
for p in range(2, isqrt(isqrt(cap)) + 1):
    s, A = 4, p**4
    while A <= cap:
        for d in (-2, -1, 1, 2):
            T = A - d
            if T > cap or gcd(A, T) != 1:
                continue
            fa, ft = factor(p), factor(T)
            if fa is None or ft is None or len((fa.keys() | ft.keys()) - base) > 1:
                continue
            if all(e % s == 0 for e in ft.values()):
                continue
            qs = [1]
            for t, e in ft.items():
                qs = [q*t**j for q in qs for j in range(e//s + 1)]
            for q in qs:
                k = T // q**s
                assert k >= 2 and k*q**s == T and gcd(p, k*q) == 1
                # Check Legendre's open interval by integer powers.
                assert (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s
                P = abs(d)*p*k*q
                key = (s,p,q,k,d)
                assert key not in rows
                rows[key] = (P, Fraction(min(A,T)**2,P**3),
                             Fraction(max(A,T)**2,P**3), q == max(qs))
        s, A = s+1, A*p

assert len(rows) == 51 and sum(v[3] for v in rows.values()) == 44
outside = {key: v for key,v in rows.items()
           if key[0] > 10 or key[3] > 5000 or key[2] > 10**7}
print("Outside prior unrestricted box: total, maximal q, q>=2:",
      len(outside), sum(v[3] for v in outside.values()), sum(key[2]>=2 for key in outside))
print("Outside-box rows (s,p,q,k,d):", sorted(outside))
print("All q>=2 rows (s,p,q,k,d), P, Rmin, Rmax:")
for key,v in sorted(rows.items(), key=lambda item:item[1][1], reverse=True):
    if key[2] >= 2:
        print(key, *v[:3])
print("Counts by |d|:", sorted(Counter(abs(key[-1]) for key in rows).items()))
print("Wins (min,max):", sum(v[1]>1 for v in rows.values()), sum(v[2]>1 for v in rows.values()))
```
