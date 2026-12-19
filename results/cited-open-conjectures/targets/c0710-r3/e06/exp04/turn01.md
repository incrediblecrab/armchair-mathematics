```python
from fractions import Fraction as F
from math import gcd, isqrt, prod
from collections import Counter

T = (0, 1, 11, 13, 30, 45)
S = {0, 1, 11, 13, 20, 29, 30, 37, 45, 48, 51, 52, 56}
cuts = [(b, flip, {b + (45-i if flip else i) for i in T})
        for b in range(12) for flip in (False, True)]
print("distinct T cuts:", len({frozenset(C) for _, _, C in cuts}))
print("cuts contained in the supplied survivor S:",
      [(b, flip) for b, flip, C in cuts if C <= S])

d = (3, 17, 25)
c = max(d)
I = sorted({(c+s*h)//2 for h in d for s in (-1, 1)})
e = tuple(h*h for h in d)
D = prod(e)
f = tuple(-D//h for h in e)
P = (F(325, 12)**2, F(125*253*323, 12**3))
R = (F(0), F(D))

def add(P, Q, roots):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    u, v = Q
    if x == u and y == -v:
        return None
    if x == u:
        l = sum(prod(x-roots[j] for j in range(3) if j != i)
                for i in range(3)) / (2*y)
    else:
        l = (v-y)/(u-x)
    w = l*l + sum(roots) - x - u
    return w, l*(x-w)-y

def mult(n, P, roots):
    Q = None
    while n:
        if n & 1:
            Q = add(Q, P, roots)
        n //= 2
        if n:
            P = add(P, P, roots)
    return Q

for name, roots, pt in [('U', e, P), ('Z, X=-DZ', f, R)]:
    assert pt[1]**2 == prod(pt[0]-h for h in roots)
    counts = []
    g = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        if len({h % p for h in roots}) != 3:
            continue
        sq = Counter(y*y % p for y in range(p))
        n = 1 + sum(sq[prod(x-h for h in roots) % p] for x in range(p))
        if gcd(g, n) != g:
            counts.append((p, n))
        g = gcd(g, n)
    gP = mult(g, pt, roots)
    print(name, "roots", roots, "torsion-bound witnesses", counts,
          "gcd", g, "x(g*point)", None if gP is None else gP[0])

def sqrt_rat(x):
    if x < 0:
        return None
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return F(a, b) if a*a == x.numerator and b*b == x.denominator else None

def square(n):
    return n >= 0 and isqrt(n)**2 == n

print("six indices:", I)
B = [i for i in range(57) if square(1+24*i)]
print("N=57 benchmark indices:", B)
Q = None
stats = Counter()
for k in range(1, 65):
    Q = add(Q, P, e)
    assert Q is not None
    x = Q[0]
    for j in range(-1, 3):
        U = x if j == -1 else e[j] + prod(e[j]-e[t] for t in range(3) if t != j)/(x-e[j])
        stats["x-coordinates tested"] += 1
        if U <= c*c:
            continue
        stats["U>c^2"] += 1
        z = sqrt_rat(U)
        if z is None:
            continue
        stats["rational z>c"] += 1
        slope = 2/(z-c)
        u, v = slope.as_integer_ratio()
        A, q = v*v, u*v
        if not all(square(A+i*q) for i in I):
            continue
        stats["six individual squares"] += 1
        H = {i for i in range(c-56, 57) if square(A+i*q)}
        counts = [sum(s <= i < s+57 for i in H) for s in range(c-56, 1)]
        print("lift:", "k", k, "torsion root", None if j == -1 else e[j],
              "z", z, "slope", slope, "A,q", (A,q),
              "six roots", [isqrt(A+i*q) for i in I],
              "window counts (starts -31 through 0)", counts,
              "winning starts", [i+c-56 for i,n in enumerate(counts) if n > len(B)])
print("bounded first-quotient totals:", dict(stats))
```
