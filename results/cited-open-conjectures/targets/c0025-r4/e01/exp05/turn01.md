```python
from collections import Counter
from fractions import Fraction
from itertools import product
import sympy as s

# F4 = F2[x]/(x^2+x+1), with 2=x and 3=x+1. Addition is XOR.
mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
def first_nonzero(v):
    return next((a for a in v if a), 0)

points = [v for v in product(range(4), repeat=3) if first_nonzero(v) == 1]
line = {tuple(mul[k][a] for a in v): i
        for i, v in enumerate(points) for k in (1, 2, 3)}

# Every nonzero scalar has cube 1, so normalizing the first nonzero
# entry selects exactly one SL3(4) lift per projective transformation.
hist = Counter()
for M in product(range(4), repeat=9):
    if first_nonzero(M) != 1:
        continue
    a, b, c, d, e, f, g, h, i = M
    det = (mul[a][mul[e][i] ^ mul[f][h]] ^
           mul[b][mul[d][i] ^ mul[f][g]] ^
           mul[c][mul[d][h] ^ mul[e][g]])
    if det != 1:
        continue
    fixed = 0
    for j, (u, v, w) in enumerate(points):
        image = (mul[a][u] ^ mul[b][v] ^ mul[c][w],
                 mul[d][u] ^ mul[e][v] ^ mul[f][w],
                 mul[g][u] ^ mul[h][v] ^ mul[i][w])
        fixed += (line[image] == j)
    hist[fixed] += 1

order = sum(hist.values())
assert len(points) == 21 and order == 20160
assert sum(k*n for k, n in hist.items()) == order
print("PSL3(4) fixed points -> number of elements:", sorted(hist.items()))
print("derangements / order:", hist[0], "/", order, "=", Fraction(hist[0], order))

q = s.symbols("q", integer=True, positive=True)
Q, T = q - 1, q**2 + q + 1
cubic = (T - 3)/(3*T)  # 3 divides q-1
assert cubic.subs(q, 4) == s.Rational(hist[0], order)
print("cubic delta minus 2/7:", s.factor(cubic - s.Rational(2, 7)))

# Extract degrees 0..3 of (1+u)^Q by truncated convolution.
u = [0] + [(-1)**j / s.prod(q**i - 1 for i in range(1, j+1))
           for j in range(1, 4)]
power = [1, 0, 0, 0]
coeff = [0]*4
for r in range(4):
    for j in range(4):
        coeff[j] += s.ff(Q, r) * power[j] / s.factorial(r)
    power = [sum(power[j-i]*u[i] for i in range(j+1)) for j in range(4)]

# Division by 1-t makes the degree-three coefficient the partial sum.
B = s.factor(sum(coeff))
assert s.factor(B - ((1 - Q**-2)/3 + q/(Q*(q**3 - 1)))) == 0
print("d>3 lower bound:", B)
print("bound at q=4:", B.subs(q, 4))
print("bound minus 2/7:", s.factor(B - s.Rational(2, 7)))
print("2/7 minus target:", s.Rational(2, 7) - s.Rational(89, 325))
```
