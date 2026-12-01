```python
from math import comb
from fractions import Fraction

def uniform_gamma(r, s):
    euler = [1]
    p = [comb(s - 1, r - 1)] + [0] * (r - 1)
    for j in range(r - 1):
        w = comb(s, j) * comb(s - j - 1, r - j - 1)
        for k, c in enumerate(euler):
            for i in range(1, r - j):
                p[k + i] += w * c
        nxt = [0] * (j + 1)
        for k, c in enumerate(euler):
            nxt[k] += (k + 1) * c
            if j > k:
                nxt[k + 1] += (j - k) * c
        euler = nxt
    a = p[0]
    b = p[1] - (r - 1)*a
    c = p[2] - comb(r - 1, 2)*a - (r - 3)*b
    return a, b, c

def L(r, s):
    a, b, c = uniform_gamma(r, s)
    return 16*a - 4*b + c  # 16 G_{U(r,s)}(-1/4)

for r in (5, 6):
    loss = L(r, r)
    def F(s):
        return -r*L(r, s) + loss*comb(s, r - 1)
    # Each uniform coefficient is polynomial in s of degree at most r-1
    # by Prop. 6.9. Thus these Newton coefficients certify the identity.
    row = [F(r + k) for k in range(r + 1)]
    coeff = []
    while row:
        coeff.append(row[0])
        row = [v - u for u, v in zip(row, row[1:])]
    assert coeff[-1] == 0
    assert all(F(s) == sum(c*comb(s-r, k) for k, c in enumerate(coeff))
               for s in range(r, 65))
    print("r =", r, "16 G_U(r,r)(-1/4) =", loss)
    print("F(s) coefficients of binom(s-r,k), k=0,...,r:", coeff)
    print("F strictly increasing for s >= r:",
          coeff[1] > 0 and min(coeff[2:]) >= 0)
    # Every circuit-hyperplane consumes r distinct (r-1)-sets outside
    # those contained in B. Hence r*m <= binom(n,r-1)-binom(h,r-1).
    # If loss <= 0 then -16*r*G_M(-1/4) >= F(n)-F(h).
    print("certified upper bound for G_M(-1/4) at smallest (n,h):",
          Fraction(F(r+1)-F(r+2), 16*r))
```
