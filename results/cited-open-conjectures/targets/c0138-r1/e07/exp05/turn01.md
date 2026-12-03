```python
from bisect import bisect_left
from fractions import Fraction
from functools import cache
from math import isqrt

primes = [x for x in range(2, 128) if all(x % t for t in range(2, isqrt(x) + 1))]
bases = [x for x in primes if x <= 31]

@cache
def degrees(m):
    return tuple(s for s in range(4, m + 1) if m % s == 0)

def convergent(p, q, k, s):
    if q == 1:
        return (2*p-1)**s < k*2**s and k < (p+1)**s
    v = pow(p, -1, q)
    u = (p*v-1)//q
    return ((p+u)**s < k*(q+v)**s and
            k*(2*q-v)**s < (2*p-u)**s)

counts = [0]*5
wins = [0, 0]
best_R = [(0, 1, None), (0, 1, None)]
above = [[], []]
for h in bases:
    hp = [1]
    while hp[-1] < 127 * 31**63:
        hp.append(hp[-1]*h)
    for j in bases:
        if j == h:
            continue
        jp = [j**i for i in range(64)]
        for C in primes:
            if C in (h, j):
                continue
            counts[0] += 1
            for n in range(64):
                T = C*jp[n]
                i = bisect_left(hp, T)
                assert hp[i] != T
                counts[1] += 1
                for m in (i-1, i):
                    counts[2] += 1
                    H = hp[m]
                    d = H-T
                    M, U = sorted((H,T))
                    for s in degrees(m):
                        e, rem = divmod(n,s)
                        p, q, k = hp[m//s], jp[e], C*jp[rem]
                        P = abs(d)*p*k*q
                        counts[3] += 1
                        counts[4] += q > 1
                        den = P**3
                        for z, X in enumerate((M,U)):
                            num = X*X
                            wins[z] += num > den
                            a, b, _ = best_R[z]
                            record = num*b > den*a
                            high = X**5 > P**7
                            if record or high:
                                obj = (h,j,C,m,n,s,p,q,k,d,X,P)
                                if record:
                                    best_R[z] = (num,den,obj)
                                if high:
                                    above[z].append(obj)

print("prime choices, exponent targets, bracketing powers, presentations, q>1:", counts)
print("wins (min,max):", wins)
for z in range(2):
    a,b,obj = best_R[z]
    print(("min","max")[z], "max R:", Fraction(a,b), obj,
          "convergent:", convergent(obj[6],obj[7],obj[8],obj[5]))
    upper = [v for v in above[z] if v[-2]**50 > v[-1]**73]
    print("gain > 7/5:", len(above[z]), "gain > 73/50:", len(upper))
    print("above 73/50 (h,j,C,m,n,s,p,q,k,d,numerator argument,P):", upper[:12])
```
