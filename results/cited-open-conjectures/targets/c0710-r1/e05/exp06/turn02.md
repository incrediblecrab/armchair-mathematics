```python
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import primerange

M = (0, 2, 3, 10, 13, 17, 22, 33, 35, 36, 44, 48, 54)
D = {35: (35, 31, 9), 46: (42, 26, 20), 57: (51, 31, 13)}
e = sorted(d*d for d in D[35])

def square(n):
    return n >= 0 and isqrt(n)**2 == n

for s, ds in D.items():
    pairs = [(i, j) for i, j in combinations(M, 2) if i+j == s]
    assert sorted(j-i for i, j in pairs) == sorted(ds)
    print("sum", s, "pairs", pairs)

# At good p, prime-to-p torsion injects under reduction. Choose two
# primes that also exclude each other's residue characteristic.
counts = []
cert = None
for p in primerange(5, 500):
    if len({r % p for r in e}) < 3:
        continue
    sq = {t*t % p for t in range(1, p)}
    n = 1
    for x in range(p):
        f = prod(x-r for r in e) % p
        n += 1 if f == 0 else 2 if f in sq else 0
    for l, m in counts:
        if gcd(m, n) == 4 and m % p and n % l:
            cert = ((l, m), (p, n))
            break
    if cert:
        break
    counts.append((p, n))
assert cert is not None
print("good primes and group orders:", cert)
print("rank zero; all rational points:", ["O"] + [(x, 0) for x in e])

wins = []
for x in e:
    assert square(x)
    for sign in (-1, 1):
        w = 11 + sign*isqrt(x)
        vals = [(w+s-46)**2 - d*d for s, ds in D.items() for d in ds]
        print("X", x, "w", w, "s=35 differences", vals[:3],
              "passed all nine", all(map(square, vals)))
        if w == 46:
            # Here a=0, and 2q and 3q cannot both be squares for q!=0.
            print("  a=0: ratio of terms at 3 and 2 is 3/2")
            continue
        r = Fraction(2, w-46)
        u, v = r.numerator, r.denominator
        a, q = v*v, u*v
        hits = [n for n in range(55) if square(a+n*q)]
        print("  (q,a)", (q, a), "square indices", hits,
              "mask hits", len(set(hits).intersection(M)))
        if set(M).issubset(hits):
            wins.append((55, q, a, hits))
bench = [n for n in range(55) if square(1+24*n)]
print("benchmark", len(bench), bench, "full-mask certificates", wins)
```
