```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from sympy import factorint, isprime, primerange, sqrt_mod

def chi(x, q):
    v = pow(x % q, (q - 1) // 2, q)
    return -1 if v == q - 1 else v

def first_primes(r, M, N):
    k = max(0, (10_000_001 - r) // M + 1)
    out = []
    while len(out) < N:
        p = r + k*M
        if isprime(p):
            out.append(p)
        k += 1
    return out

sizes = {11: 64, 13: 64, 17: 32, 19: 12, 23: 4}
groups = {}
r, M, prod, negprod = 431, 840, F(1), F(1)
print("q #E a_q chi least_residue CRT_residue modulus optimized_product gain_over_all_minus", flush=True)
for q in primerange(11, 38):
    points = 1 + sum((y*y + x*y + y - x**3 - x*x + 3*x - 1) % q == 0
                     for x in range(q) for y in range(q))
    a = q + 1 - points
    local = lambda s: F((q-s)**2, q*(q+1-a*s))
    s = 1 if a >= 3 else -1
    assert local(s) > local(-s)
    u = next(j for j in range(1, q) if chi(-8*j, q) == s)
    r += M * (((u-r)*pow(M, -1, q)) % q)
    M *= q
    prod *= local(s)
    negprod *= local(-1)
    print(q, points, a, s, u, r, M, prod, prod/negprod, flush=True)
    if q in sizes:
        groups[q] = first_primes(r, M, sizes[q])

Amax = isqrt(8*max(max(v) for v in groups.values())//3)
spf = list(range(Amax+1))
for q in range(2, isqrt(Amax)+1):
    if spf[q] == q:
        for i in range(q*q, Amax+1, q):
            if spf[i] == i:
                spf[i] = q
pp, inv = [1]*(Amax+1), [0]*(Amax+1)
for a in range(2, Amax+1):
    q = spf[a]
    m = a//q
    pp[a] = q*pp[m] if m % q == 0 else q
    if pp[a] != a:
        inv[a] = pow(a//pp[a], -1, pp[a])

def class_number(t):
    # Reduced [a,2k,c]: ac=t+k*k, -a<2k<=a<=c; k>=0 when a=c.
    A = isqrt(4*t//3)
    roots = [()]*(A+1)
    roots[1] = (0,)
    h = 1
    for a in range(2, A+1):
        Q = pp[a]
        d = a//Q
        if d == 1:
            roots[a] = tuple(sqrt_mod(-t, a, all_roots=True))
        elif roots[d] and roots[Q]:
            I = inv[a]
            roots[a] = tuple(x + d*(((y-x)*I) % Q)
                             for x in roots[d] for y in roots[Q])
        if a*a < t:
            h += len(roots[a])
        else:
            for x in roots[a]:
                k = x if 2*x <= a else x-a
                delta = t + k*k - a*a
                h += delta > 0 or (delta == 0 and k >= 0)
    return h

def r2(m):
    while m % 2 == 0:
        m //= 2
    if m % 4 == 3:
        return 0
    v = 4
    for q, e in factorint(m).items():
        if q % 4 == 1:
            v *= e+1
        elif e % 2:
            return 0
    return v

@lru_cache(None)
def measure(p):
    t = 2*p
    h = class_number(t)
    rf, live, first = 0, 0, None
    for w in range(isqrt(t)//5+1):
        c = r2(t-25*w*w)
        if c:
            live += 1
            if first is None:
                first = w
            rf += (1 if w == 0 else 2)*c
    assert rf % 16 == 0
    b = F(5*rf-12*h, 16)
    score = -4*b/(3*h)
    assert score == 1-F(5*rf, 12*h)
    return score, p, h, rf, b, live, first

def witness(row):
    score, p, h, rf, b, live, w = row
    if w is None:
        return None
    m = 2*p - 25*w*w
    for u in range(isqrt(m//2)+1):
        v = isqrt(m-u*u)
        if v*v != m-u*u:
            continue
        if u % 2 == 0:
            u, v = v, u
        u = u if u % 5 == 1 else -u
        v = v if v % 5 == 1 else -v
        x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        n = (p-1)//10
        assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
        return n, x, y, z
    raise AssertionError("positive slice without a witness")

assert measure(11)[:5] == (1, 11, 2, 0, F(-3, 2))
print("row = (signed_score, p, h, rf, b, live_nonnegative_w, first_w)", flush=True)
allrows = {}
for B, ps in groups.items():
    rows = sorted((measure(p) for p in ps), reverse=True)
    allrows.update((v[1], v) for v in rows)
    print("B", B, "count", len(rows), "p endpoints", ps[0], ps[-1],
          "positive/zero/negative scores", tuple(sum((v[0]>0)-(v[0]<0)==s for v in rows) for s in (1,0,-1)),
          "range", str(rows[-1][0]), str(rows[0][0]), "min_rf", min(v[3] for v in rows), flush=True)
    for row in rows[:3]:
        print("ranked", *(str(x) for x in row), flush=True)
    print("best P witness (n,x,y,z)", witness(rows[0]), flush=True)
print("distinct", len(allrows), "misses", [p for p,v in allrows.items() if not v[3]], flush=True)
```
