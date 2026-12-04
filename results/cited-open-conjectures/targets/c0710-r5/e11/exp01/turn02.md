```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod
from sympy import factorint

W = 56
coeff = [(k, l, k*l) for k in range(1, W+1) for l in range(1, W//k+1)]

@lru_cache(None)
def fac(n):
    return tuple((int(p), int(e)) for p, e in factorint(n).items())

Rlist = [r for r in range(2, W+1) if len(fac(r)) == 1]
four = []
zero_hist = Counter()
branches = Counter()

for R in Rlist:
    @lru_cache(None)
    def eligible(n):
        return {p: tuple(p**j for j in range(1, e+1) if p**j >= R)
                for p, e in fac(n) if R % p and p**e >= R}

    for k1, l1, g1 in coeff:
        for k2, l2, g2 in coeff:
            A = (k2-R*k1)*(k2+R*k1)
            D = (R*l2-l1)*(R*l2+l1)
            lo, hi = g1-W, W-g2

            if A == D == 0:
                branches["identical"] += 1
                continue
            if A == 0 or D == 0:
                branches["one_zero"] += 1
                for H in range(lo, hi+1):
                    B = 2*R*(g2-g1+2*H)
                    n, d = (D, B) if A == 0 else (B, A)
                    if n*d <= 0:
                        continue
                    t = gcd(n, d)
                    P, C = abs(n)//t, abs(d)//t
                    if gcd(R, P*C) != 1:
                        continue
                    f = fac(P) + fac(C)
                    if all(p**e >= R for p, e in f):
                        zero_hist[1+len(f)] += 1
                continue

            branches["nonzero"] += 1
            ac, dp = eligible(abs(A)), eligible(abs(D))
            primes = ac.keys() | dp.keys()
            if len(primes) < 8:
                continue
            # Independently allocate eight distinct primes, each wholly to one side.
            for S in combinations(sorted(primes), 8):
                choices = [[(1, b) for b in ac.get(p, ())]
                           + [(b, 1) for b in dp.get(p, ())] for p in S]
                for placement in product(*choices):
                    P = prod(b for b, _ in placement)
                    C = prod(b for _, b in placement)
                    M = R*P*C
                    H = Fraction(A*P*P + D*C*C - 2*M*(g2-g1), 4*M)
                    four.append((R, k1, l1, k2, l2, P, C, str(H), lo, hi))
    eligible.cache_clear()

print("coefficient cases:", dict(branches))
print("one-zero reduced ratios by omega(RPC), with multiplicity:", sorted(zero_hist.items()))
print("nonzero cases: (R,k1,l1,k2,l2,P,C,required H,lowest H,highest H)")
for row in sorted(four):
    print(row)
```
