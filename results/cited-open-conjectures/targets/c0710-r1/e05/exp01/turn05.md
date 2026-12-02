```python
from collections import Counter
from math import prod
from sympy import primerange

# For q=B*d, group 13 roots by residues modulo d. If one group has h
# roots, divide its gaps by d. The resulting integers have diameter D
# with d*D^2 < 56*B, and after a common shift are unit square roots mod B
# (gcd(d,B)=1). For h=7 or 4, B^k divides their Vandermonde, k=9 or 2:
# each odd prime power splits the h points into two signs. At 2^e, e>=2,
# all differences are even and at least k pairs agree modulo 2^(e-1).
# The shifted Chebyshev determinant and Hadamard give
# V^2 <= h^h * D^(h*(h-1)) / 2^(2*(h-1)^2).
# Hence for d one odd prime power, 512*d^24 < 7^28*q^3;
# for two, d^4 < 5488*q; for three, d^2 < 56*q.
Q = 10**9
assert 7**28 < 512*10**21
# Thus every odd prime power exactly dividing a possible q has z^8 < 10^7*q.
zcap = 1
while (zcap+1)**8 < 10**7*Q:
    zcap += 1
ps = list(primerange(3,zcap+1))
options = []
for p in ps:
    zs = []
    z = p
    while z <= zcap:
        zs.append(z)
        z *= p
    options.append(zs)

counts = Counter()
by_two = Counter()
smallest = []
remaining = []
def visit(start, odd, factors):
    if factors:
        fs = sorted(factors, reverse=True)
        s, t = len(fs), 1
        while odd*t <= Q:
            q = odd*t
            r2 = 1 if t <= 2 else (2 if t == 4 else 4)
            if q > 640 and (1 << s)*r2 >= 32:
                counts["generated"] += 1
                if q//fs[0] <= 100000:
                    counts["cofactor<=100000"] += 1
                elif 512*fs[0]**24 >= 7**28*q**3:
                    counts["one odd power"] += 1
                elif s >= 2 and (fs[0]*fs[1])**4 >= 5488*q:
                    counts["two odd powers"] += 1
                elif s >= 3 and prod(fs[:3])**2 >= 56*q:
                    counts["three odd powers"] += 1
                else:
                    # Use t itself as a coprime divisor as well. If it has
                    # r2 residue classes, adjoining j odd powers costs 2^j.
                    d, c, failed = t, r2, False
                    for j in range(s+1):
                        if c > 8:
                            break
                        if ((c <= 2 and 512*d**24 >= 7**28*q**3) or
                            (c <= 4 and d**4 >= 5488*q) or d*d >= 56*q):
                            failed = True
                            break
                        if j < s:
                            d *= fs[j]
                            c *= 2
                    if failed:
                        counts["including 2-part"] += 1
                    else:
                        counts["survive"] += 1
                        by_two[t] += 1
                        remaining.append((q,t,tuple(fs)))
            t *= 2
    for i in range(start,len(ps)):
        if odd*ps[i] > Q:
            break
        for z in options[i]:
            if odd*z > Q:
                break
            visit(i+1,odd*z,factors+(z,))
visit(0,1,())
print("range, exact odd prime power cap, filter counts:",Q,zcap,dict(counts))
print("survivors by 2-part:",sorted(by_two.items()))
print("smallest survivors (q,2-part,descending odd prime powers):",sorted(remaining)[:12])
print("survivors outside reported q/R^2 sweep:",
      sum(q > 512*((1 << len(fs))*(1 if t<=2 else 2 if t==4 else 4))**2
          for q,t,fs in remaining))
```
