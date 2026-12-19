```python
from math import gcd, isqrt, prod
from fractions import Fraction
from functools import lru_cache
from sympy import factorint, isprime

seeds = [(u, v) for u in range(2, 65) for v in range(1, u)
         if gcd(u, v) == 1 and (u-v) % 2 and 0 < abs(u*u-6*u*v+v*v) <= 127]

@lru_cache(None)
def factors(n):
    assert 0 < n < 2**64
    f = {int(l): int(a) for l, a in factorint(n).items()}
    assert prod(l**a for l, a in f.items()) == n
    assert all(isprime(l) for l in f)  # Deterministic in this range.
    return f

seen = set()
visits = square_k = wins = convergents = 0
best = best_conv = largest_q = None
steps = []
for U, V in seeds:
    u, v, j = U, V, 0
    h = abs(U*U - 6*U*V + V*V)
    while u < 2**64:
        visits += 1
        if (u, v) not in seen:
            seen.add((u,v))
            p, T = u+v, 16*u*v*(u-v)**2
            assert p**4-T == h*h and gcd(p,T) == 1
            F = {2:4}
            for x, mult in ((u,1),(v,1),(u-v,2)):
                for l, a in factors(x).items():
                    F[l] = F.get(l,0) + mult*a
            q = prod(l**(a//4) for l,a in F.items())
            k = prod(l**(a%4) for l,a in F.items())
            assert k*q**4 == T and q % 2 == 0
            if isqrt(k)**2 == k:
                square_k += 1
            else:
                P = h*h*p*k*q
                R = Fraction(T*T, P**3)
                assert R == Fraction(q**5,h**6*p**3*k)
                win = R > 1
                wins += win
                # Sufficient exact convergence certificate, not a necessity.
                conv = (2*p*q-1)**4 < 16*k*q**8 < (2*p*q+1)**4
                convergents += conv
                rec = (R,(U,V),j,u,v,p,q,k,h,T,P)
                if best is None or R > best[0]:
                    best = rec
                if conv and (best_conv is None or R > best_conv[0]):
                    best_conv = rec
                if largest_q is None or q > largest_q[6]:
                    largest_q = rec
                if win:
                    print("WITNESS",rec,"Legendre",conv,flush=True)
        u,v,j = 6*u-v,u,j+1
    steps.append(j)
print("seeds, min/max terms per seed, visits, distinct",len(seeds),min(steps),max(steps),visits,len(seen))
print("square-k skipped, nonsquare-k, Legendre certificates, wins",
      square_k,len(seen)-square_k,convergents,wins)
print("records: (R,seed,j,u,v,p,q,k,h,T,P)")
print("best",best)
print("best Legendre-certified",best_conv)
print("largest completely extracted q",largest_q)
```
