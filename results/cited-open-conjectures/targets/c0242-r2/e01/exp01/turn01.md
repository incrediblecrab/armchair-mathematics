```python
from collections import Counter
from math import comb
from sympy import Poly, Rational, ZZ, isprime, symbols

X = symbols("k")
p = 65537
sizes = range(8194, 10001, 2)
rows = [n for n in sizes if not any(isprime(t) for t in range(n - 2, n + 2))]

# Coefficients in ascending order.
def linear(a, c, d):
    b = [0] * (len(a) + 1)
    for j, v in enumerate(a):
        b[j] += c * v
        b[j + 1] += d * v
    return b  # (c + d*X)*a

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def mod_gcd_degree(a, b):
    a = trim([v % p for v in a])
    b = trim([v % p for v in b])
    while len(b) > 1:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            scale = a[-1] * inv % p
            for j, v in enumerate(b):
                a[shift + j] = (a[shift + j] - scale * v) % p
            trim(a)
        a, b = b, a
    return 0 if b else len(a) - 1

stats = {w: Counter() for w in range(1, 8)}
hits = []
for n in rows:
    for w, s in stats.items():
        terms, corrections = [], []
        for i in range(w + 1):
            # T_i = (-1)^i R_i * (k+1)...(k+w).
            t = [1]
            for j in range(i):
                t = linear(t, j - n, 1)
            for j in range(i + 1, w + 1):
                t = linear(t, j, 1)
            terms.append(t)
            # ((n-2k-2i)^2 - (n-2k)^2)/4 = i*(2k+i-n).
            corrections.append(linear(t, i * (i - n), 2 * i))

        for mask in range(1 << (w - 1)):
            B = (0,) + tuple(i for i in range(1, w) if mask & (1 << (i-1))) + (w,)
            a = list(map(sum, zip(*(terms[i] for i in B))))
            b = list(map(sum, zip(*(corrections[i] for i in B))))
            s["masks"] += 1
            s["placements"] += n // 2 - w
            if mod_gcd_degree(a, b) == 0:
                continue
            s["mod_survivors"] += 1
            A = Poly.from_list(a[::-1], X, domain=ZZ)
            C = Poly.from_list(b[::-1], X, domain=ZZ)
            G = A.gcd(C)
            if G.degree() == 0:
                continue
            s["exact_nonconstant_gcd"] += 1
            if G.degree() == 1:
                roots = [Rational(-G.nth(0), G.nth(1))]
                if 2 * roots[0] == n - w:
                    s["only_midpoint_root"] += 1
            else:
                roots = G.ground_roots()
            for r in roots:
                if r.is_Integer and 0 <= r < n // 2 - w:
                    k = int(r)
                    S = sorted({x for i in B for x in (k + i, n - k - i)})
                    weights = [(-1)**x * comb(n, x) for x in S]
                    moments = tuple(sum(v * x**j for x, v in zip(S, weights))
                                    for j in range(4))
                    assert moments == (0, 0, 0, 0), (n, k, B, moments)
                    hits.append((n, k, B, S, moments))

print("even sizes:", len(sizes), "prime-bound skips:", len(sizes)-len(rows),
      "searched:", len(rows))
for w, s in stats.items():
    assert s["masks"] == len(rows) * 2**(w-1)
    print("width", w, dict(s))
print("totals:", dict(sum(stats.values(), Counter())))
print("certified hits (n, k, B, support, raw moments):", hits)
```
