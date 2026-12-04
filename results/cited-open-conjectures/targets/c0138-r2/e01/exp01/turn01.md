```python
from fractions import Fraction
from math import gcd
from sympy import integer_nthroot

CAP = 1 << 22

def certified_prefix(k, s):
    bits = 64
    while True:
        den = 1 << bits
        target = k << (s * bits)
        lo = int(integer_nthroot(target, s)[0])
        assert lo**s < target < (lo + 1)**s
        u, v, w, z = lo, den, lo + 1, den
        p0, p1, q0, q1 = 0, 1, 1, 0
        prefix = []
        while v and z:
            a, r = divmod(u, v)
            b, t = divmod(w, z)
            if a != b:
                break
            p0, p1 = p1, a*p1 + p0
            q0, q1 = q1, a*q1 + q0
            prefix.append((a, p1, q1))
            if q1 > CAP:
                return prefix
            u, v, w, z = v, r, z, t
        bits *= 2

total = hits = upper_hits = 0
control = None
for s in range(4, 13):
    roots = tested = 0
    best_num, best_den = 0, 1
    upper_num, upper_den = 0, 1
    for k in range(2, 2049):
        if integer_nthroot(k, s)[1]:
            continue
        roots += 1
        cf = certified_prefix(k, s)
        for i, (_, p, q) in enumerate(cf[:-1]):
            if p*q <= 1 or gcd(p, k) != 1:
                continue
            tested += 1
            x, y = p**s, k*q**s
            d, M, C = x-y, min(x, y), max(x, y)
            P = abs(d)*p*k*q
            num, upper, den = M*M, C*C, P**3
            margin = num - den
            if (s, k, p, q) == (5, 109, 23, 9):
                assert (d, M, P) == (2, 6436341, 45126)
                control = (d, M, P, margin, str(Fraction(num, den)))
            if num*best_den > best_num*den:
                best_num, best_den = num, den
                best = (k, p, q, d, [a for a, _, _ in cf[:i+1]], cf[i+1][0])
            if upper*upper_den > upper_num*den:
                upper_num, upper_den = upper, den
            if upper >= den:
                upper_hits += (upper > den)
                hits += (margin > 0)
                print("THRESHOLD", dict(s=s, k=k, p=p, q=q, d=d, M=M, C=C,
                      P=P, margin=margin, upper_margin=upper-den,
                      prefix=[a for a, _, _ in cf[:i+1]], next_a=cf[i+1][0]))
    total += tested
    print("s", s, "irrational_roots", roots, "tested", tested,
          "max_M²/P³", Fraction(best_num, best_den),
          "(k,p,q,d,prefix,next_a)", best,
          "max_C²/P³", Fraction(upper_num, upper_den), flush=True)

assert control is not None
print("CONTROL (d,M,P,margin,ratio)", control)
print("TOTAL tested", total, "min_hits", hits, "max_hits", upper_hits)
```
