```python
from itertools import accumulate, permutations
from fractions import Fraction
from math import comb, factorial, prod

orders = sorted(set(permutations((1, 1, 2, 2, 3, 4))))
assert len(orders) == 180

def staircase(s, K):
    cells = [(i, j) for i in range(s) for j in range(i, s)]
    bit = {c: 1 << h for h, c in enumerate(cells)}
    pred = [bit.get((i-1, j), 0) | bit.get((i, j-1), 0) for i, j in cells]
    ideals = [0]
    for h, p in enumerate(pred):
        ideals += [I | (1 << h) for I in ideals if I & p == p]
    assert len(ideals) == 2**s
    sub = [[i for i, I in enumerate(ideals) if I & J == I] for J in ideals]
    sup = [[i for i, I in enumerate(ideals) if I & J == J] for J in ideals]
    below = [[int(I == 0) for I in ideals]]
    above = [[int(I == (1 << len(cells))-1) for I in ideals]]
    for _ in range(K):
        below.append([sum(below[-1][i] for i in v) for v in sub])
        above.append([sum(above[-1][i] for i in v) for v in sup])
    marked = [i for i, I in enumerate(ideals) if I & bit[0, s-1]]
    vectors = {}
    for k in range(1, K+1):
        cdf = [sum(below[q][i] * above[k-q][i] for i in marked)
               for q in range(k+1)]
        v = [b-a for a, b in zip(cdf, cdf[1:])]
        assert cdf[0] == 0 and min(v) >= 0
        assert sum(v)*prod(i+j+1 for i,j in cells) == prod(k+i+j for i,j in cells)
        vectors[k] = v
    return vectors

def ribbon(v, order):
    for a in reversed(order):  # order is (a_1,...,a_6), top to bottom
        v = list(accumulate(reversed(v)))[::-1]  # upper left u <= lower right y
        for _ in range(a):
            v = list(accumulate(v))
    return sum(v)

def differences(values):
    C = []
    while values:
        C.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return C

for s in (4, 5):
    d = 19 + s*(s+1)//2
    D = factorial(d)
    vectors = staircase(s, d+1)
    basis = []
    falling = [1]
    for j in range(d+1):
        basis.append([c*(D//factorial(j)) for c in falling])
        falling = [a-j*b for a,b in zip([0]+falling, falling+[0])]

    linear = {}
    signs = [0, 0, 0]  # negative, zero, positive; nonconstant powers only
    first_negative = None
    for order in orders:
        vals = [0] + [ribbon(vectors[k], order) for k in range(1, d+2)]
        C = differences(vals[:-1])
        assert vals[1] == 1 and sum(comb(d+1,j)*c for j,c in enumerate(C)) == vals[-1]
        P = [sum(C[j]*basis[j][r] for j in range(r,d+1)) for r in range(d+1)]
        L = Fraction(P[1], D)
        assert L == sum(Fraction((-1)**(j-1)*C[j],j) for j in range(1,d+1))
        linear[order] = L
        for r in range(1,d+1):
            signs[1 + (P[r] > 0) - (P[r] < 0)] += 1
            if P[r] < 0 and first_negative is None:
                first_negative = (order, r, Fraction(P[r],D), C[1:])

    print("s, degree, orders, distinct linear coefficients:", s, d, len(orders), len(set(linear.values())))
    for name, value in (("minimum", min(linear.values())), ("maximum", max(linear.values()))):
        ties = [order for order in orders if linear[order] == value]
        print(name, value, "first top-to-bottom order", ties[0], "multiplicity", len(ties))
    print("nonconstant coefficient signs (-,0,+):", signs)
    if first_negative:
        print("negative certificate (order, power, coefficient, C_1 through C_d):", first_negative)
```
