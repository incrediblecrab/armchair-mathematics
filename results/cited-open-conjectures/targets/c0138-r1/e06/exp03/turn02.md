```python
from fractions import Fraction
from math import gcd

# Close n=1..7 and check whether an even least residue at n=8
# hides a better (though not winning) score at the next representative.
x, m = 2, 3
rows = []
for n in range(1, 12):
    q = 3**n
    while m < q**5:
        lifts = [x + j*m for j in range(3)
                 if pow(x + j*m, 5, 3*m) == 2]
        assert len(lifts) == 1
        x, m = lifts[0], 3*m

    p = x if x % 2 else x + m
    if p**5 - 2 < 2*m:
        p += 2*m
    k, rem = divmod(p**5 - 2, m)
    assert rem == 0 and k >= 2 and gcd(p, k*q) == 1
    # k cannot be a fifth power: p^5 and (q*h)^5 cannot differ by 2.
    assert p**4 > 4*q  # error < 2/(q*p^4) < 1/(2*q^2)
    M, P = p**5 - 2, 2*p*k*q
    R, S = Fraction(M*M, P**3), Fraction(p**10, P**3)
    assert R == Fraction(q**12, 8*p**3*M) and R < S < 2*R
    # Both R and S=R*(1+2/M)^2 strictly decrease with p for fixed q.
    rows.append((n, p, q, k, R, S))
    print("n, least residue, least admissible p, q, wins:", n, x, p, q, R > 1, S > 1)

# The preceding full lift found at most 10 leading zero trits.
# Thus every representative has p >= 3^(5n-11) throughout 8..131072.
# Since 8*(p^5-2)>p^5, for n>=12 we have R<3^-248 and S<2*3^-248.
for lo in (1, 8):
    for col, label, factor in ((4, "smaller", 1), (5, "larger", 2)):
        n, p, q, k, R, S = row = max(rows[lo-1:], key=lambda t: t[col])
        score = row[col]
        assert Fraction(factor, 3**248) < score < 1
        print("maximum through n=131072:", lo, label, "n,p,q,k =", n, p, q, k)
        if lo == 1:
            print("exact score:", score)
        else:
            h = 0
            while score.numerator * 3**(h+1) <= score.denominator:
                h += 1
            print("exact bracket: 3^(-%d) < score <= 3^(-%d)" % (h+1, h))
```
