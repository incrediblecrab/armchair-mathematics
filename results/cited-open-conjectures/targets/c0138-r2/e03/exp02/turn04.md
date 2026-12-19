```python
from math import gcd, isqrt
from fractions import Fraction
from sympy import factorint

# Search the same w block by its complementary factor h:
# p^2 + 1 = h*w^4. A solution gives a negative Pell solution (p, y=w^2).
# This searches beyond w=10^7 without imposing a cap on u, v, or q.
H = 32_000_000
PC = 10**36
W = 10_000_000

prime = bytearray(b"\x01") * (H + 1)
prime[:2] = b"\x00\x00"
for l in range(2, isqrt(H) + 1):
    if prime[l]:
        prime[l*l::l] = bytes((H-l*l)//l + 1)

# Odd primes dividing h divide p^2+1, and hence are 1 mod 4.
# Also w is odd, so h == p^2+1 mod 16.
ok = bytearray(H + 1)
for r in (1, 2, 5, 10):
    ok[r::16] = b"\x01" * ((H-r)//16 + 1)
for l in range(3, H + 1, 4):
    if prime[l]:
        ok[l::l] = bytes(H//l)
del prime

def odd_fourth_part(t):
    t //= t & -t
    out = 1
    for l, e in factorint(t).items():
        out *= int(l)**(int(e)//4)
    return out

def search():
    ds = norms = squares = big = full = 0
    best = {}
    max_w = (0,)
    hits = []
    h = ok.find(b"\x01", 2)
    while h >= 0:
        a0 = isqrt(h)
        if a0*a0 != h:
            ds += 1
            # Every p/y of norm -1 is reduced and differs from sqrt(h)
            # by 1/[y^2*(sqrt(h)+p/y)] < 1/(2*y^2): it is a convergent.
            # For convergent i the norm is (-1)^(i+1) times the next
            # complete denominator. Enumerate directly up to the p cap.
            m, b, a = 0, 1, a0
            xp, x, yp, y = 1, a0, 0, 1
            minus = True
            while x <= PC:
                m = b*a - m
                b = (h-m*m)//b
                if b == 1 and minus:
                    assert x*x+1 == h*y*y
                    norms += 1
                    w = isqrt(y)
                    if w > 1 and w % 2 and w*w == y:
                        squares += 1
                        max_w = max(max_w, (w, x, h))
                        big += (w > W)
                        u = odd_fourth_part(x-1)
                        v = odd_fourth_part(x+1)
                        q = u*v*w
                        U = x**4-1
                        k, rem = divmod(U, q**4)
                        assert rem == 0 and k >= 2 and gcd(x, k*q) == 1
                        assert gcd(u,v) == gcd(u*v,w) == 1
                        P = x*k*q
                        n, d = q**9, x**3*U
                        assert U**2*d == P**3*n
                        three = min(u, v) > 1
                        full += three
                        for cat in (("all", "three") if three else ("all",)):
                            if cat not in best or n*best[cat][1] > d*best[cat][0]:
                                best[cat] = (n, d, x, q, k, u, v, w, h)
                        if n > d:
                            hits.append((x, q, k, u, v, w, h, U**2, P**3))
                a = (a0+m)//b
                xp, x = x, a*x+xp
                yp, y = y, a*y+yp
                minus = not minus
        h = ok.find(b"\x01", h+1)
    print("h cap, p cap:", H, PC)
    print("nonsquare h, norm -1 solutions, odd square y>1, w>10^7, three-block:",
          ds, norms, squares, big, full)
    print("largest (w,p,h):", max_w)
    for cat, (n,d,*params) in best.items():
        print(cat, "max R:", Fraction(n,d), "(p,q,k,u,v,w,h):", tuple(params))
    print("hits:", hits)
    if not hits:
        # For an uncovered hit w>=W+1. Below this p cap,
        # (p^2+1)/(W+1)^4 < H+1, forcing the integer h <= H.
        cap = min(PC, isqrt((H+1)*(W+1)**4-2))
        print("combined uniform p exclusion through:", cap)

search()
```
