```python
from bisect import bisect_right
from itertools import count
from math import gcd, isqrt
from sympy import isprime

primes = []
for p in count(10**7 + 11, 20):
    if all(pow(-8*p, (q-1)//2, q) == q-1 for q in (3, 7, 13, 17)) and isprime(p):
        primes.append(p)
        if len(primes) == 32:
            break

forms = {p: [] for p in [11] + primes}
limits = {p: isqrt(8*p // 3) for p in forms}
for a in range(1, max(limits.values()) + 1):
    targets = {}
    for p in forms:
        if a <= limits[p]:
            targets.setdefault((-2*p) % a, []).append(p)
    for j in range(a//2 + 1):
        for p in targets.get(j*j % a, ()):
            c = (j*j + 2*p) // a
            b = 2*j
            if c < a or gcd(a, b, c) != 1:
                continue
            forms[p].append((a, b, c))
            if 0 < b < a < c:
                forms[p].append((a, -b, c))

def bad_triples(t):
    vals = [v for v in range(1, isqrt(t)+1) if v % 5 in (2, 3)]
    root = {v*v: v for v in vals}
    triples = []
    W = 0
    for i, u in enumerate(vals):
        if 3*u*u > t:
            break
        m = t - u*u
        for v in vals[i:bisect_right(vals, isqrt(m//2))]:
            w = root.get(m - v*v)
            if w is not None:
                triples.append((u, v, w))
                W += 8 * (1 if u == w else 3 if u == v or v == w else 6)
    return triples, W

def P(x, y, z):
    return x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2

def direct_f(t, first_only=False):
    vals = [v for v in range(1, isqrt(t)+1) if v % 5 in (1, 4)]
    root = {v*v: v for v in vals}
    total, witness = 0, None
    for w in range(isqrt(t)//5 + 1):
        m = t - 25*w*w
        for u in vals[:bisect_right(vals, isqrt(m//2))]:
            v = root.get(m - u*u)
            if v is None:
                continue
            total += 4 * (1 if u == v else 2) * (1 if w == 0 else 2)
            if witness is None:
                U, V = (u, v) if u % 2 else (v, u)
                U = U if U % 5 == 1 else -U
                V = V if V % 5 == 1 else -V
                nums = (U-1, V+5*w-1, V-5*w-1)
                assert all(k % 10 == 0 for k in nums)
                witness = tuple(k//10 for k in nums)
                assert 20*P(*witness) + 2 == t
                if first_only:
                    return None, witness
    return total, witness

assert forms[11] == [(1, 0, 22), (2, 0, 11)]
assert bad_triples(22) == ([(2, 3, 3)], 24)
assert direct_f(22) == (0, None)
print("control p=11: forms", forms[11], "triples,W", bad_triples(22), "r_f=0")

ranked = sorted(primes, key=lambda p: (len(forms[p]), p))
print("all (p,h) in prime order:", [(p, len(forms[p])) for p in primes])
print("p n h sorted_bad_triples_count W 12h-W r_f P_witness")
for p in ranked[:8]:
    h = len(forms[p])
    triples, W = bad_triples(2*p)
    gap = 12*h - W
    rf, witness = direct_f(2*p)
    assert gap == 3*rf
    print(p, (p-1)//10, h, len(triples), W, gap, rf, witness)
    if gap == 0:
        print("COUNTEREXAMPLE CERTIFICATE: p, forms, bad triples:", p, forms[p], triples)

remaining = [(p, direct_f(2*p, first_only=True)[1]) for p in ranked[8:]]
print("remaining 24: number with verified P witnesses:", sum(w is not None for p, w in remaining))
for p, witness in remaining:
    if witness is None:
        triples, W = bad_triples(2*p)
        assert W == 12*len(forms[p])
        print("COUNTEREXAMPLE CERTIFICATE: n, p, forms, bad triples:", (p-1)//10, p, forms[p], triples)
```
