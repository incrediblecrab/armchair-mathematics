```python
from fractions import Fraction
from math import comb

score = (6, 6, 6, 2, 1, 0, 0, 0, 1, 2, 6, 6, 6)

def balanced_profile(r):
    return (r//2, r//2, (r+1)//2, (r+1)//2)

def numerator(r):
    p = [1]
    for a in balanced_profile(r):
        q = [comb(a, j)*comb(r-a, 3-j) for j in range(4)]
        out = [0]*(len(p)+3)
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                out[i+j] += x*y
        p = out
    assert sum(p) == comb(r, 3)**4
    return sum(x*y for x, y in zip(p, score))

# For r = base + 2u, each transfer factor has coefficients polynomial
# in u of degree <= 3. Thus D(u) has degree <= 12. Its Newton
# coefficients certify its sign for every nonnegative integer u.
for base in (8, 9):
    def D(u):
        r = base + 2*u
        return 15*numerator(r) - 6*comb(r, 3)**4
    row = [D(u) for u in range(16)]
    coeff = []
    while row:
        coeff.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    assert all(c == 0 for c in coeff[13:])
    assert all(c > 0 for c in coeff[:13])
    print("r =", base, "+ 2u; Newton coefficients of D:", coeff[:13])

# Realize the profile at *every* vertex. Classes are Z/5; labels are
# Z/r. Retain the cyclic base orientation iff (x+y) mod r < ceil(r/2).
def arc(i, x, j, y, r):
    assert i != j
    return ((j-i) % 5 in (1, 2)) == ((x+y) % r < (r+1)//2)

for r in range(7, 33):
    for i in range(5):
        for x in range(r):
            p = sorted(sum(arc(i,x,j,y,r) for y in range(r))
                       for j in range(5) if j != i)
            assert tuple(p) == balanced_profile(r) and sum(p) == 2*r
            if x < 3:
                assert sum(arc(i,x,j,y,r) for j in range(5) if j != i
                           for y in range(3)) == 6
print("Host profiles and a W3=0 subset verified for r=7,...,32.")
print("Exact clipped means for the family at r=7,8,9:",
      [str(Fraction(15*numerator(r), comb(r,3)**4)) for r in (7,8,9)])
print("Limiting clipped mean:",
      Fraction(15*sum(comb(12,s)*score[s] for s in range(13)), 2**12))
```
