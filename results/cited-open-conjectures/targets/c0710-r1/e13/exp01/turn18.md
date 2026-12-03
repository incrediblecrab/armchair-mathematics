```python
from itertools import combinations, product
from math import isqrt, prod
from collections import Counter

# Arithmetic consequence of the 11-column certificate, not a search for
# progressions: minimize the normalized step still allowed by the sign tests.
# Use the log's reported necessities 120 | G and G > 24*(B1*B2*B5*B6*B7)^2.
# The new certificate requires at least 12 weight columns. Each B is a
# positive power of its own prime, including B=2^(v2(G)-2), and G=4*prod(B).
def primes_upto(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def H(bs):
    b = sorted(bs, reverse=True)
    return prod(b[j] for j in (0,1,4,5,6))

incumbent = (8,9,25,7,11,13,17,19,23,29,31,37)
upper = 4*prod(incumbent)
assert upper % 120 == 0 and upper > 24*H(incumbent)**2
small = primes_upto(70)

# The descending weights dominate the descending list of the first n primes,
# coordinatewise. Thus all n>=13 are handled by a single monotone bound.
lb13 = 24*H(small[:13])**2
assert lb13 >= upper
lower = list(reversed(small[:12]))
cap = isqrt((upper-1)//24) // prod(lower[j] for j in (1,4,5,6))
print("feasible parameter-only upper bound:", upper)
print("G must exceed for n>=13:", lb13)
print("at n=12 and G<=upper, largest permissible weight:", cap)

def powers(p):
    t = p
    while t <= cap:
        yield t
        t *= p

opts = {p:tuple(powers(p)) for p in primes_upto(cap)}
counts = Counter()
passed = []
for rem in combinations([p for p in opts if p>5],9):
    bases = (2,3,5)+rem
    if 4*prod(bases)>upper:
        continue
    for b in product(*(opts[p] for p in bases)):
        g = 4*prod(b)
        if g > upper:
            continue
        counts["G<=incumbent"] += 1
        h = H(b)
        if g <= 24*h*h:
            continue
        counts["pass both sign bounds"] += 1
        passed.append((g,h,b))
passed.sort()
assert passed and any(g==upper for g,_,_ in passed)
print("twelve-column parameter counts:", sorted(counts.items()))
print("least admissible G, H, weights in prime-base order:", passed[0])
g,h,b = passed[0]
print("sorted weights:", sorted(b,reverse=True))
print("exact margin G-24H^2:",g-24*h*h)
print("These are parameter bounds only; no square indices are asserted for this G.")
```
