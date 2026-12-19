```python
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappush, heapreplace
from math import gcd, lcm
import sys

sys.set_int_max_str_digits(0)

def pade(s, n):
    def row(sign):
        c = [F(1)]
        for j in range(1, n + 1):
            i = n + 1 - j
            c.append(c[-1] * F(i * (s*i + sign), s*j*(2*n + 1 - j)))
        return c

    a, b = row(1), row(-1)
    t = [F(1)]
    for j in range(1, 2*n + 1):
        t.append(t[-1] * F(1 - s*(j-1), s*j))
    for j in range(2*n + 1):
        assert sum(b[i]*t[j-i] for i in range(min(n, j)+1)) == (a[j] if j <= n else 0)
    scale = lcm(*(x.denominator for x in a+b))
    A, B = ([int(scale*x) for x in row] for row in (a, b))
    assert gcd(*A, *B) == 1
    return A, B

@dataclass(slots=True)
class Hit:
    seed: tuple  # (s,u,v,k,n)
    p: int
    q: int
    d: int
    g: int
    num: int
    den: int
    conv: bool

    def __lt__(self, other):
        e = self.num.bit_length() - self.den.bit_length()
        f = other.num.bit_length() - other.den.bit_length()
        if abs(e-f) >= 2:
            return e < f
        return self.num * other.den < other.num * self.den

def decade(h):
    e = len(str(h.num)) - len(str(h.den))
    return e - int(h.num * 10**max(-e, 0) < h.den * 10**max(e, 0))

def convergent(s, k, p, q, d):
    # On the root's side of p/q, the CF-cylinder endpoint is the
    # mediant with the Farey parent on that side. The root is irrational.
    left = d > 0
    r = pow(p, -1, q)
    if not left:
        r = q-r
    a = p + (p*r + (-1 if left else 1))//q
    b = q+r
    return a**s < k*b**s if left else a**s > k*b**s

def describe(h):
    s, u, v, k, n = h.seed
    return dict(seed=h.seed, p=h.p, q=h.q, signed_d=h.d, cancellation=h.g,
                R=str(F(h.num, h.den)), floor_log10_R=decade(h),
                convergent=h.conv,
                legendre=(2*h.p*h.q-1)**s < k*(2*h.q*h.q)**s < (2*h.p*h.q+1)**s)

leaders = []
for s in (5, 7, 9):
    forms = [pade(s, n) for n in range(1, 13)]
    powers = {i**s for i in range(1, 17)}
    counts, seen, by_order = Counter(), set(), {}
    best_conv = most_cancelled = None
    for v in range(2, 25):
        vs = v**s
        for u in range(4*v+1, 16*v):
            if gcd(u, v) != 1:
                continue
            counts["centers"] += 1
            us = u**s
            lo, rem = divmod(us, vs)
            assert rem
            for k in (lo, lo+1):
                if k <= 15000 or k in powers:
                    continue
                counts["seeds"] += 1
                H = k*vs-us
                common = gcd(H, us)
                h, a = H//common, us//common
                basis = [1]
                for n, (C, E) in enumerate(forms, 1):
                    basis = [a*t for t in basis] + [h*basis[-1]]
                    U = u*sum(c*t for c, t in zip(C, basis))
                    V = v*sum(e*t for e, t in zip(E, basis))
                    assert U > 0 and V > 0
                    g = gcd(U, V)
                    p, q = U//g, V//g
                    counts["specializations"] += 1
                    if q <= 10**10:
                        continue
                    counts["large_q"] += 1
                    if gcd(p, k) != 1:
                        continue
                    counts["eligible"] += 1
                    key = (k, p, q)
                    if key in seen:
                        continue
                    seen.add(key)
                    A, T = p**s, k*q**s
                    d = A-T
                    assert d
                    P = abs(d)*p*k*q
                    num, den = min(A, T)**2, P**3
                    conv = convergent(s, k, p, q, d)
                    hit = Hit((s,u,v,k,n), p, q, d, g, num, den, conv)
                    counts["convergents"] += conv
                    counts["wins"] += num > den
                    counts["ties"] += num == den
                    counts["larger_numerator_at_least_one"] += max(A, T)**2 >= den
                    if num > den:
                        L, B, U1 = (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s
                        print("WIN", describe(hit), "P", P,
                              "Legendre integer margins", B-L, U1-B, flush=True)
                    if n not in by_order or by_order[n] < hit:
                        by_order[n] = hit
                    if conv and (best_conv is None or best_conv < hit):
                        best_conv = hit
                    if most_cancelled is None or most_cancelled.g < g:
                        most_cancelled = hit
                    if len(leaders) < 5:
                        heappush(leaders, hit)
                    elif leaders[0] < hit:
                        heapreplace(leaders, hit)

    print("DEGREE", s, dict(counts), "distinct", len(seen))
    print("best", describe(max(by_order.values())))
    print("best convergent", describe(best_conv) if best_conv else None)
    print("floor(log10(max R)) by order 1..12",
          [decade(by_order[n]) if n in by_order else None for n in range(1, 13)])
    print("largest primitive-form cancellation: seed, gcd, floor(log10 R)",
          most_cancelled.seed, most_cancelled.g, decade(most_cancelled), flush=True)

print("GLOBAL TOP FIVE, ranked by exact cross products")
for h in sorted(leaders, reverse=True):
    print(describe(h))
```
