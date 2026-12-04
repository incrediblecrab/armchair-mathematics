```python
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from sympy import integer_nthroot

# Reverse the CRT search: fix w, then recover the maximal u and v from p.
# (uv)^4 <= p^2-1 gives
# R^4 <= w^36 (p^2-1)^5 / [p^12 (p^2+1)^4] < w^36/p^10.
# Thus every hit has p^5 < w^18, in particular p < w^4. No lifts are needed.
W = 10_000_000
sieve = bytearray(b"\x01") * (W + 1)
sieve[:2] = b"\x00\x00"
for l in range(2, isqrt(W) + 1):
    if sieve[l]:
        sieve[l*l::l] = bytes((W-l*l)//l + 1)
primes = [l for l in range(3, W+1, 2) if sieve[l]]
split = [l for l in primes if l % 4 == 1]
del sieve

@lru_cache(maxsize=32768)
def local_root(l, z):
    m = z**4
    a = 2
    while pow(a, (l-1)//2, l) == 1:
        a += 1
    t = pow(a, (m//l)*(l-1)//4, m)
    assert (t*t+1) % m == 0
    return m, t

def odd_fourth_part(n):
    n //= n & -n
    result = 1
    limit = isqrt(isqrt(n))
    assert limit <= W
    for l in primes:
        if l > limit:
            break
        if n % l == 0:
            e = 0
            while n % l == 0:
                n //= l
                e += 1
            result *= l**(e//4)
            limit = isqrt(isqrt(n))
    return result

edges = [100, 10_000, 1_000_000, W]
# admissible w>1, roots, surviving roots, survivors with all three blocks, hits
stats = [[0]*5 for _ in edges]
best = {}
hits = []

def visit(w, roots):
    i = next(i for i, e in enumerate(edges) if w <= e)
    row = stats[i]
    row[0] += 1
    row[1] += len(roots)
    bound = w**18
    for p in roots:
        if p**5 >= bound:
            continue
        row[2] += 1
        u, v = odd_fourth_part(p-1), odd_fourth_part(p+1)
        full = min(u, v) > 1
        row[3] += int(full)
        q = u*v*w
        U = p**4-1
        k, rem = divmod(U, q**4)
        assert not rem and k >= 2 and gcd(p, k*q) == 1
        assert gcd(u,v) == gcd(u*v,w) == 1
        num, den = q**9, p**3*U
        for category in (("all", "three") if full else ("all",)):
            key = (i, category)
            if key not in best or num*best[key][1] > den*best[key][0]:
                best[key] = num, den, p, q, k, u, v, w
        if num > den:
            row[4] += 1
            hits.append((p, q, k, u, v, w, U**2, (p*k*q)**3))

def extend(b, B, roots, start):
    for j in range(start, bisect_right(split, W//b)):
        l = split[j]
        z = l
        while b*z <= W:
            w = b*z
            m, t = local_root(l, z)
            if b == 1:
                out = (t, m-t)
            else:
                inv = pow(B, -1, m)
                out = tuple(r + B*(((s-r)*inv) % m)
                            for r in roots for s in (t, m-t))
            visit(w, out)
            if j+1 < len(split) and split[j+1] <= W//w:
                extend(w, B*m, out, j+1)
            z *= l

extend(1, 1, (0,), 0)
print("bands (disjoint), counts [w, roots, p^5<w^18, three-block survivors, hits]")
for i, edge in enumerate(edges):
    print(edge, stats[i])
    for cat in ("all", "three"):
        if (i, cat) in best:
            a, b, p, q, k, u, v, w = best[i, cat]
            assert Fraction(a, b) == Fraction((p**4-1)**2, (p*k*q)**3)
            print("  filtered max", cat, Fraction(a,b), "(p,q,k,u,v,w)", (p,q,k,u,v,w))
print("totals", [sum(col) for col in zip(*stats)], "hits", hits[:10])
# For w>1, w^4 | p^2+1 forces p>w^2. Any hit therefore needs q^9>w^14.
# w=1 was already excluded by p^5<w^18. This gives a uniform odd-q range.
print("uniform odd-q cap implied by w coverage:", integer_nthroot(W**14, 9)[0])
```
