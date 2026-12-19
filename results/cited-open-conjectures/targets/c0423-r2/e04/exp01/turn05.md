```python
from math import gcd, isqrt, prod
from sympy import factorint, isprime, primerange
from sympy.ntheory.modular import crt

# Explain why w=21 recurred: these positive slices cannot be struck by
# ANY of the prescribed primes, independently of Y.
def wj(j):
    return 450*j*j + 192*j + 21

for Y in (q for q in primerange(7, 200) if q % 4 == 3):
    Q = [q for q in primerange(3, Y+1) if q % 4 == 3]
    a, M = map(int, crt([40]+Q, [31]+[(q+1)//2 for q in Q]))
    lo = max(Y, 10_000_001)
    p = a + ((lo-a)//M + 1)*M
    while not isprime(p):
        p += M
    t = 2*p
    W = isqrt(t)//5
    J = (isqrt(192**2 + 1800*(W-21)) - 192)//900
    assert wj(J) <= W < wj(J+1)
    out = dict(Y=Y, W=W, guaranteed_local_survivors=J+1)
    if t < 2**64:
        good = subtotal = 0
        for j in range(J+1):
            k, w = 15*j+2, wj(j)
            assert 5*w-1 == (3*k+4)**2 + k*k
            assert 5*w+1 == (3*k+3)**2 + (k+3)**2
            assert gcd(3*k+4,k) in (1,2,4) and gcd(3*k+3,k+3) in (1,2)
            m = t-25*w*w
            assert m % 8 == 5 and all(m % q for q in Q)
            F = {int(q):int(e) for q,e in factorint(m).items()}
            assert prod(q**e for q,e in F.items()) == m and all(isprime(q) for q in F)
            bad = sorted(q for q,e in F.items() if q%4 == 3 and e%2)
            if j == 0:
                out["w21_odd_valuation_blockers"] = bad
            if not bad:
                good += 1
                subtotal += 8*prod(e+1 for q,e in F.items() if q%4 == 1)
        out.update(final_survivors_in_subfamily=good, contribution_to_rf=subtotal)
    print(out, flush=True)
```
