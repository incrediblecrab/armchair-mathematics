```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

# Turn 1 residues R_6,...,R_17 in lexicographic order of (u,v,w).
residues = [
    (1,-2,1,54,-494,1828,-3702,4564,-3539,1694,-459,54),
    (2,-8,14,32,-400,1492,-3016,3716,-2882,1380,-374,44),
    (1,1,-20,99,-461,1471,-2883,3535,-2744,1316,-357,42),
    (2,-6,0,62,-378,1254,-2470,3030,-2352,1128,-306,36),
    (1,-2,11,-46,-54,708,-1882,2604,-2139,1054,-289,34),
    (2,-8,22,-48,-48,596,-1560,2148,-1762,868,-238,28),
    (1,1,-13,29,-153,687,-1609,2163,-1764,868,-238,28),
    (2,-6,6,2,-114,582,-1378,1854,-1512,744,-204,24),
    (1,-2,28,-216,694,-1196,1212,-728,241,-34,0,0),
    (2,-8,36,-188,568,-972,988,-596,198,-28,0,0),
    (1,1,1,-111,463,-881,939,-581,196,-28,0,0),
    (2,-6,18,-118,414,-762,806,-498,168,-24,0,0),
]

# Write sum_j R_{6+j} x^j = sum_i b_i x^i (1-x)^(11-i).
# Integrating against x^(n+5) recovers L(n) term by term.
rows = []
for mu, R in zip(product((5,6,7), (3,4), (1,2)), residues, strict=True):
    b = [sum(R[j] * comb(11-j, i-j) for j in range(i+1)) for i in range(12)]
    assert all(R[j] == sum(b[i] * (-1)**(j-i) * comb(11-i, j-i)
                           for i in range(j+1)) for j in range(12))
    assert b[5:] == [8,0,0,0,0,0,0]
    L2 = sum(Fraction(r, 8+j) for j, r in enumerate(R))
    assert L2 == sum(Fraction(v * factorial(11-i), prod(range(8+i,20)))
                     for i, v in enumerate(b[:6]))
    rows.append((mu, b[:6], L2))
    print(mu, "b[0:6] =", b[:6], "L(2) =", L2)

print("componentwise minima:", [min(b[i] for _, b, _ in rows) for i in range(6)])
print("L(2) minimum:", min((v, mu) for mu, _, v in rows))
print("L(2) maximum:", max((v, mu) for mu, _, v in rows))
```
