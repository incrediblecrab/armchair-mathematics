```python
from fractions import Fraction as F
from itertools import product
from math import factorial

# F4 = F2[t]/(t^2+t+1), encoded as 0, 1, t, t+1. Addition is XOR.
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (0,1,3,2)
V = list(product(range(4), repeat=3))

def normalize(v):
    s = next(x for x in v if x)
    return tuple(mul[inv[s]][x] for x in v)

def dot(a, b):
    return mul[a[0]][b[0]] ^ mul[a[1]][b[1]] ^ mul[a[2]][b[2]]

P = [v for v in V if any(v) and normalize(v) == v]
index = {v: i for i, v in enumerate(P)}
line = {v: index[normalize(v)] for v in V if any(v)}
dots = {r: [dot(r, p) for p in P] for r in V}

def fixed_lines(rows):
    x, y, z = (dots[r] for r in rows)
    return [i for i, v in enumerate(zip(x, y, z)) if line[v] == i]

total = point_der = antiflag_der = 0
# Every scalar in F4* has cube 1. Normalizing the first row picks
# exactly one representative of each scalar coset in SL3(4).
for a in P:
    for b in V:
        cross = tuple(mul[a[(i+1)%3]][b[(i+2)%3]] ^
                      mul[a[(i+2)%3]][b[(i+1)%3]] for i in range(3))
        for c in V:
            if dot(cross, c) != 1:
                continue
            total += 1
            fixed = fixed_lines((a,b,c))
            if not fixed:
                point_der += 1
                antiflag_der += 1
            else:
                fixed_covectors = fixed_lines(zip(a,b,c))
                if not any(dots[P[h]][i] for h in fixed_covectors for i in fixed):
                    antiflag_der += 1

assert total == (64-1)*(64-4)*(64-16)//9
antiflags = sum(bool(dot(h,p)) for h in P for p in P)
print("PSL3(4): degree, derangements, order, fraction")
print("points:   ", len(P), point_der, total, F(point_der,total))
print("antiflags:", antiflags, antiflag_der, total, F(antiflag_der,total))

def D(n):
    return sum(F((-1)**i, factorial(i)) for i in range(n+1))

target = F(89,325)
# For n >= 5 the j=2 term uses D_(n-2) <= D4 = 3/8,
# sharper than the proposed 1/2. Remaining losses are unchanged.
bounds = {
    "n=3, q=3": (1-F(1,13))/3,
    "n=3, q>=4": (1-F(3,21))/3,
    "n=4": D(4)-F(1,16)-F(1,40),
    "n>=5, proposed": D(5)-F(1,16)-F(1,52)-F(1,121),
    "n>=5, sharpened": D(5)-D(4)/8-F(1,52)-F(1,121),
}
for case, bound in bounds.items():
    print(case, "bound =", bound, "margin over 89/325 =", bound-target)
    assert bound > target
assert F(point_der,total) == bounds["n=3, q>=4"] == F(2,7)
assert min(bounds["n=4"], bounds["n>=5, sharpened"]) > F(2,7)
```
