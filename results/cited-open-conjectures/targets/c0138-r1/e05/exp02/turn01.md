```python
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
import sys

sys.set_int_max_str_digits(0)
degrees = (4, 5, 7, 11, 13)
best = {}
totals = Counter()

def primitive_pair(s, n):
    # Common scale n! s^n clears every generalized binomial denominator.
    a0 = comb(2*n, n) * factorial(n) * s**n
    pair = []
    for sign in (1, -1):
        a = [a0]
        for j in range(1, n+1):
            h = n-j+1
            v, rem = divmod(a[-1]*h*(s*h+sign), (2*n-j+1)*s*j)
            assert rem == 0
            a.append(v)
        pair.append(a)
    A, B = pair
    g = gcd(*A, *B)
    return [v//g for v in A], [v//g for v in B]

def convergent(p, q, k, s, d):
    # On the root's side of p/q, the continued-fraction cylinder ends
    # at the mediant with the Farey parent on that side.
    if q == 1:
        h = 1 if d > 0 else 0
    else:
        h = pow(p, -1, q)
        if d < 0:
            h = q-h
    r = (p*h + (-1 if d > 0 else 1)) // q
    v = (p+r)**s - k*(q+h)**s
    return v < 0 if d > 0 else v > 0

def update(key, x, y, data):
    old = best.get(key)
    if old is None or x*old[1] > old[0]*y:
        g = gcd(x, y)
        best[key] = (x//g, y//g, data)

def display(key):
    if key in best:
        x, y, data = best[key]
        print(key, "R =", Fraction(x, y), "(s,n,t,u,k,p,q,d,g,M,P) =", data,
              flush=True)
    else:
        print(key, "no admissible tuple", flush=True)

for s in degrees:
    count = Counter()
    perfect = {j**s for j in range(1, 4109)}
    for n in range(1, 33):
        A, B = primitive_pair(s, n)
        offsets = {}
        for u in range(-12, 13):
            if u:
                offsets[u] = list(zip((a*u**j for j, a in enumerate(A)),
                                      (b*u**j for j, b in enumerate(B))))
        for t in range(2, 4097):
            if B[-1] % t:
                continue
            count["divisor_parameters"] += 1
            for u, coeffs in offsets.items():
                if 2*abs(u) > t or gcd(t, u) != 1:
                    continue
                count["specializations"] += 1
                k = t**(s-1)*(t+u)
                if k in perfect:
                    count["rational_root"] += 1
                    continue
                R = S = 0
                for a, b in coeffs:
                    R, S = R*t+a, S*t+b
                assert R > 0 and S > 0
                g = gcd(t*R, S)
                p, q = t*R//g, S//g
                if p*q <= 1 or gcd(p, k) != 1:
                    continue
                count["coprime_eligible"] += 1
                H, T = p**s, k*q**s
                d = H-T
                assert d != 0
                if not convergent(p, q, k, s, d):
                    continue
                count["convergents"] += 1
                M, P = min(H, T), abs(d)*p*k*q
                x, y = M*M, P**3
                data = (s, n, t, u, k, p, q, d, g, M, P)
                if max(H, T)**2 > y:
                    count["larger_term_wins"] += 1
                if x > y:
                    count["original_wins"] += 1
                    print("WITNESS", data, "M² − P³ =", x-y, flush=True)
                update("overall", x, y, data)
                inside = ((4 <= s <= 10 and k <= 5000 and q <= 10**7)
                          or (s == 4 and q <= 100000)
                          or (s == 5 and q <= 3000))
                if not inside:
                    count["outside_convergents"] += 1
                    update(("outside", s), x, y, data)
                    update("outside_all", x, y, data)
                    if q >= 2:
                        update("outside_q>=2", x, y, data)
                    if n >= 2:
                        update("outside_n>=2", x, y, data)
    print("degree", s, dict(count), flush=True)
    display(("outside", s))
    totals.update(count)

print("TOTAL", dict(totals), "original_wins", totals["original_wins"],
      "larger_term_wins", totals["larger_term_wins"])
for key in ("overall", "outside_all", "outside_q>=2", "outside_n>=2"):
    display(key)
```
