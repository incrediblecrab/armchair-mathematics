```python
from math import gcd
from hashlib import sha256
from collections import Counter

P = (2, 3, 5, 7, 11, 13)
B = (63, 39, 27, 22, 18, 17)
full = (1 << len(P)) - 1

# In a primitive a+b=c the three prime supports are disjoint.
# The two smallest supports have size <= 3, even if one term is 1.
small = {0: [1]}
for mask in range(1, full + 1):
    if mask.bit_count() > 3:
        continue
    bit = mask & -mask
    k = bit.bit_length() - 1
    small[mask] = [v * P[k]**e for e in range(1, B[k]+1)
                   for v in small[mask ^ bit]]

allowed = {}
for mask in small:
    allowed[mask] = {v for sub in small if not (sub & ~mask)
                     for v in small[sub]}

def fits(z, mask):
    if z < 1:
        return False
    if mask in allowed:
        return z in allowed[mask]
    for k, p in enumerate(P):
        if mask & (1 << k):
            e = 0
            while z % p == 0:
                z //= p
                e += 1
            if e > B[k]:
                return False
    return z == 1

order = sorted(small, key=lambda m: (m.bit_count(), m))
sol = {(1, 1, 2)}
pairtests = 0
for h, m in enumerate(order):
    for n in order[h+1:]:
        if m & n:
            continue
        rem = full ^ (m | n)
        if rem.bit_count() < n.bit_count():
            continue
        pairtests += len(small[m]) * len(small[n])
        for x in small[m]:
            for y in small[n]:
                for z in (x+y, abs(x-y)):
                    if fits(z, rem):
                        a, b, c = sorted((x, y, z))
                        assert a+b == c and gcd(a, b) == 1
                        sol.add((a, b, c))

def val(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

by_height = sorted(sol, key=lambda t: (t[2], t[0]))
print("Full reduced exponent box: candidate pairs", pairtests,
      "unordered primitive triples", len(sol),
      "triples beyond the first window scan's cutoff", sum(c > 10**18 for a,b,c in sol))
print("Largest triples:", by_height[-5:])
print("Attained maximum exponents:", [max(val(a*b*c,p) for a,b,c in sol) for p in P])
print("Counts on successive initial prime sets:",
      [sum(all((a*b*c) % p for p in P[k:]) for a,b,c in sol)
       for k in range(1,7)])
print("SHA256, lexicographically sorted decimal `a,b,c\\n`:",
      sha256("".join(f"{a},{b},{c}\n" for a,b,c in sorted(sol)).encode("ascii")).hexdigest())

# Audit the scope of the smoothness implication on an actual short triple.
roots = (1,169,239)
A = roots[0]**2
q = roots[1]**2-A
assert [r*r for r in roots] == [A+j*q for j in range(3)]
d = gcd(roots[1]-roots[0], roots[2]-roots[0])
u, w = (roots[1]-roots[0])//d, (roots[2]-roots[0])//d
print("Short triple with an outside prime in its step:",
      "a,q", (A,q), "roots", roots, "(u,w-u,w)", (u,w-u,w),
      "17 divides q:", q % 17 == 0)
```
