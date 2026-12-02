```python
from fractions import Fraction
from itertools import count, islice
from math import isqrt
from sympy import isprime

primes = list(islice((p for p in count(10_000_011, 40) if isprime(p)), 128))
ts = [22] + [2*p for p in primes]
hs = [0] * len(ts)

# A reduced form [a, 2k, c] has ac = t+k² and |2k| <= a <= c.
# The discriminant -4t is fundamental, so every such form is primitive.
for a in range(1, isqrt(4*max(ts)//3) + 1):
    aa = a*a
    targets = {}
    for i, t in enumerate(ts):
        if 3*aa <= 4*t:
            targets.setdefault((-t) % a, []).append((i, t))
    for k in range(a//2 + 1):
        kk = k*k
        for i, t in targets.get(kk % a, ()):
            ac = t + kk
            if ac >= aa:
                hs[i] += 1 if k == 0 or 2*k == a or ac == aa else 2

def second_type(t):
    B = 0
    for r in (2, 3):
        for a in range(r, isqrt(t//3) + 1, 5):
            m = t - a*a
            for s in (2, 3):
                for b in range(a + (s-a) % 5, isqrt(m//2) + 1, 5):
                    d = m - b*b
                    c = isqrt(d)
                    if c*c == d and c % 5 in (2, 3):
                        perms = 1 if a == c else 3 if a == b or b == c else 6
                        B += 8*perms
    return B

def direct_f(t):
    rf, witness = 0, None
    for w in range(isqrt(t)//5 + 1):
        m = t - 25*w*w
        for r in (1, 4):
            for u in range(r, isqrt(m//2) + 1, 5):
                d = m - u*u
                v = isqrt(d)
                if v*v != d:
                    continue
                assert v % 5 in (1, 4)
                rf += 4 * (1 if u == v else 2) * (1 if w == 0 else 2)
                if witness is None:
                    U, V = (u, v) if u % 2 else (v, u)
                    U = U if U % 5 == 1 else -U
                    V = V if V % 5 == 1 else -V
                    nums = (U-1, V+5*w-1, V-5*w-1)
                    assert all(q % 10 == 0 for q in nums)
                    x, y, z = witness = tuple(q//10 for q in nums)
                    n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
                    assert 20*n + 2 == t
    return rf, witness

ranked = sorted(zip(hs[1:], primes))  # Break class-number ties by smaller p.
print("128-prime endpoints:", primes[0], primes[-1])
print("h range:", ranked[0][0], ranked[-1][0], "ranks 16 and 17 (h,p):", ranked[15:17])
print("p h B gap r_f n P-witness")
rows = []
for h, p in [(hs[0], 11)] + ranked[:16]:
    B = second_type(2*p)
    gap = 12*h - B
    rf, witness = direct_f(2*p)
    assert gap == 3*rf
    print(p, h, B, gap, rf, (p-1)//10, witness)
    if p == 11:
        assert (h, B, gap) == (2, 24, 0)
    else:
        rows.append((gap, p, Fraction(gap, 12*h)))
print("gap range:", min(g for g,p,q in rows), max(g for g,p,q in rows))
print("first-type fraction range:", min(q for g,p,q in rows), max(q for g,p,q in rows))
```
