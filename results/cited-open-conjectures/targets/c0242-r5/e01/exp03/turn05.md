```python
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import comb, isqrt

# Recover the sole small-c candidate independently by enumerating prime gaps.
C = 1024
limit = 2*C*C + C + 1024
sieve = bytearray(b"\x01") * (limit+1)
sieve[:2] = b"\x00\x00"
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
primes = [i for i in range(limit+1) if sieve[i]]

while True:
    hi = 2*C*C+C-1
    j = bisect_right(primes, hi)
    G = max(primes[i+1]-primes[i] for i in range(j))
    # k > 5c/12 and k <= G-1.
    new_C = min(C, (12*(G-1)-1)//5)
    print("c bound, upper bound on N, maximum bracketing gap, new c bound:",
          C, hi, G, new_C)
    if new_C == C:
        break
    C = new_C

def centered(n, a, b, c):
    m = n//2
    offsets = (a,b,c) if n%2 else (a,a+1,b,b+1,c,c+1)
    weights = [
        (-1)**((u-a)%2)*Fraction(comb(m-a,u-a),comb(n-m+u,u-a))
        for u in offsets
    ]
    return [sum(w*(n-2*(m-u))**j*(1+(-1)**((n+j)%2))
                for u,w in zip(offsets,weights)) for j in range(6)]

survivors = []
for c in range(2,C+1):
    lo, hi = 4096+c+1, 2*c*c+c-1
    kmin = 2*((5*c)//24+1)
    for i in range(bisect_right(primes,lo)-1, bisect_right(primes,hi)):
        p,q = primes[i:i+2]
        for N in range(max(lo,p+kmin), min(hi,q-1)+1):
            left = N-2*c
            r = primes[bisect_left(primes,left)]
            assert left > 2*c+1
            for k in range(kmin,min(c,N-p,r-left)+1,2):
                a,m = c-k,N-c-1
                if m+1 <= 2*(a+1)**2:
                    continue
                A = (2*a+1)*comb(N,k)
                D = (2*c+1)*comb(m-a,k)
                x = Fraction(A*a*(a+1)+D*c*(c+1), A+D)
                h = x.numerator//x.denominator
                print("m,a,c,N,k:",m,a,c,N,k,
                      "; required x_b:",x,"; floor:",h)
                print("Prime windows: upper bracket",(p,q),
                      "lower bracket",(primes[bisect_left(primes,left)-1],r))
                survivors.append((m,a,c))
                assert h < x < h+1
                for n in (2*m+1,2*m):
                    deficits = {}
                    for b in range(a+1,c,2):
                        if n%2 == 0 and not (a>=1 and c<m and min(b-a,c-b)>=3):
                            continue
                        moments = centered(n,a,b,c)
                        deficit = next(j for j,v in enumerate(moments) if v)
                        deficits.setdefault(deficit,[]).append(b)
                    print("n, exact deficit -> eligible b:", n, deficits)
print("All prime-window survivors:", survivors)
```
