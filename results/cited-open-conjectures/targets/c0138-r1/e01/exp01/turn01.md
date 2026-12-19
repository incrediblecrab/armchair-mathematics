```python
from math import gcd
from fractions import Fraction
from sympy import integer_nthroot

Q = 10**7

def prefix(n, den):
    """Include the first convergent with denominator > Q, or return None."""
    p0, p1, q0, q1 = 0, 1, 1, 0
    out = []
    while den:
        a, r = divmod(n, den)
        p0, p1 = p1, a*p1 + p0
        q0, q1 = q1, a*q1 + q0
        out.append((a, p1, q1))
        if q1 > Q:
            return out
        n, den = den, r
    return None

def certified_prefix(k, s):
    bits = 80
    while True:
        den = 1 << bits
        target = k << (bits*s)
        h, _ = integer_nthroot(target, s)
        assert h**s < target < (h+1)**s
        lo, hi = prefix(h, den), prefix(h+1, den)
        if lo is not None and lo == hi:
            return lo, h, bits
        bits *= 2

control_seen = False
for s in range(4, 11):
    roots = tested = hits = larger_term_hits = 0
    best_num, best_den = 0, 1
    best = None
    largest_next = (0,)
    for k in range(2, 5001):
        if integer_nthroot(k, s)[1]:
            continue
        roots += 1
        cf, h, bits = certified_prefix(k, s)
        for i, (_, p, q) in enumerate(cf[:-1]):
            if p*q <= 1 or gcd(p, k) != 1:
                continue
            tested += 1
            u, v = p**s, k*q**s
            d, M = u-v, min(u, v)
            P = abs(d)*p*k*q
            num, den = M*M, P**3
            a_next = cf[i+1][0]
            if a_next > largest_next[0]:
                largest_next = (a_next, k, p, q)
            if num*best_den > best_num*den:
                best_num, best_den = num, den
                best = (k, p, q, d, M, P, a_next)
            if num > den:
                hits += 1
                print("HIT (s,k,p,q,d,M,P,margin) =", (s,k,p,q,d,M,P,num-den),
                      "dyadic bracket = (h,h+1)/2^bits with (h,bits) =", (h,bits),
                      "CF through next coefficient =", [t[0] for t in cf[:i+2]])
            larger_term_hits += max(u, v)**2 > den
            if (s,k,p,q) == (5,109,23,9):
                assert (d,M,P,a_next) == (2,6436341,45126,77733)
                control_seen = True
                print("CONTROL: CF through next =", [t[0] for t in cf[:i+2]],
                      "R =", Fraction(num, den), "margin =", num-den)
    print("s =", s, "roots =", roots, "eligible =", tested,
          "hits(min,max) =", (hits, larger_term_hits),
          "maximizer(k,p,q,d,M,P,a_next) =", best,
          "max R =", Fraction(best_num, best_den),
          "margin there =", best_num-best_den,
          "largest (a_next,k,p,q) =", largest_next)
assert control_seen
```
