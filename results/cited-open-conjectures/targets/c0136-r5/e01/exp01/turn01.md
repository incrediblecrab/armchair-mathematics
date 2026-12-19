```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

# F(g,d) = 24^g g! prod_i (2d_i+1)!! <prod_i tau_{d_i}>_g.
fac = [factorial(i) for i in range(69)]
df = [1]
for i in range(1, 69):
    df.append((2*i + 1) * df[-1])

@cache
def splits(s):
    # Ordered left/right submultisets, with labeled-subset multiplicity
    # and w = sum_{i in left}(d_i-1).
    if not s:
        return (((), (), 1, 0),)
    x, m = s[0], s.count(s[0])
    return tuple(
        ((x,)*j + left, (x,)*(m-j) + right,
         comb(m, j)*mult, j*(x-1) + w)
        for left, right, mult, w in splits(s[m:])
        for j in range(m+1)
    )

@cache
def F(g, d):
    n = len(d)
    assert sum(d) == 3*g - 3 + n
    if g == 0:
        return fac[n-3] * prod(df[x] for x in d) // prod(fac[x] for x in d)
    if n == 1:
        return df[d[0]]

    k, rest = d[0], d[1:]
    if k == 1:
        return 3*(2*g - 2 + len(rest))*F(g, rest)

    total = 0
    for j, v in enumerate(rest):
        if (j and v == rest[j-1]) or k+v == 0:
            continue
        merged = tuple(sorted(rest[:j] + rest[j+1:] + (k+v-1,)))
        total += rest.count(v)*(2*v+1)*F(g, merged)
    if k == 0:
        return total

    for a in range((k-2)//2 + 1):
        b = k-2-a
        total += 12*g*(1 + int(a != b))*F(g-1, tuple(sorted(rest + (a,b))))

    # Fix the last labeled marking on the right, removing DVV's 1/2
    # for separating terms. The left dimension determines its genus h.
    for left, right, mult, w in splits(rest[:-1]):
        for a in range((-w-2) % 3, k-1, 3):
            h, b = (a+w+2)//3, k-2-a
            if 0 <= h <= g:
                L = tuple(sorted(left + (a,)))
                R = tuple(sorted(right + (rest[-1], b)))
                total += mult*comb(g,h)*F(h,L)*F(g-h,R)
    return total

def integral(g, d):
    return Fraction(F(g,d), 24**g * fac[g] * prod(df[x] for x in d))

assert integral(1, (0,2)) == Fraction(1,24)
assert integral(2, (2,3)) == Fraction(29,5760)
assert integral(2, (2,2,2)) == Fraction(7,240)

def denom_exp(q):
    d, e = q.denominator, 0
    while d % 7 == 0:
        d //= 7
        e += 1
    return e

def residue(q):
    scaled = 7**8 * q
    assert scaled.denominator % 7 != 0
    return scaled.numerator * pow(scaled.denominator, -1, 7) % 7

start = (3,)*7 + (47,)
q0 = integral(21, start)
print("start:", start, "integral:", q0, "denom_exp:", denom_exp(q0),
      "residue:", residue(q0), flush=True)

rows = []
for small in combinations_with_replacement(range(2,6), 7):
    d = small + (68-sum(small),)
    q = integral(21, d)
    r = residue(q)
    rows.append((d, denom_exp(q), r))
    if r:
        print("COUNTEREXAMPLE:", d, "integral:", q, "residue:", r, flush=True)

assert len(rows) == 120
print("7^8 residues in lexicographic profile order:", ''.join(str(r) for _,_,r in rows))
print("denominator exponent histogram:", sorted(Counter(e for _,e,_ in rows).items()))
for m in range(8):
    print("number of small 2s:", m, "histogram:",
          sorted(Counter(e for d,e,_ in rows if d.count(2) == m).items()))
d, e, r = max(rows, key=lambda row: row[1])
print("first profile attaining family maximum:", d, "denom_exp:", e,
      "integral:", integral(21,d))
```
