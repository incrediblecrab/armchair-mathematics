```python
import math
import sympy as s

t = s.symbols("t")
z = s.Poly(t, t, domain=s.ZZ)
qs = [139] + [q for q in s.primerange(89, 252) if q != 139 and s.isprime(2*q-1)]
C = [s.Poly(2, t, domain=s.ZZ), z]
while len(C) <= 2*max(qs):
    C.append(z*C[-1] - C[-2])

def primitive(a):
    g = math.gcd(*a)
    return [v//g for v in a] if g > 1 else a

def negative_remainder(a, b):
    # Every elimination scales the ordinary remainder by a positive rational.
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        g = math.gcd(a[-1], b[-1])
        u = abs(b[-1])//g
        v = (a[-1]//g) * (1 if b[-1] > 0 else -1)
        a = ([u*w for w in a[:shift]] +
             [u*w-v*y for w,y in zip(a[shift:-1], b[:-1])])
        while a and a[-1] == 0:
            a.pop()
        a = primitive(a)
    return [-w for w in a]

def sign_at(a, x):
    y = 0
    for v in reversed(a):
        y = y*x + v
    return (y > 0) - (y < 0)

def variations(signs):
    nz = [v for v in signs if v]
    return sum(a != b for a,b in zip(nz, nz[1:]))

for q in qs:
    p = 2*q-1
    T = (C[p]+1).exquo(z+1) + (C[2*q]+C[q]+1).exquo(z*z+z-1)
    assert T.degree() == 2*(q-1) and T.LC() == T.content()*2 == 2
    assert T.eval(-2) == T.eval(2) == 2
    a = [int(c) for c in reversed(T.all_coeffs())]
    b = primitive([i*a[i] for i in range(1,len(a))])
    left, right = [sign_at(a,-2)], [sign_at(a,2)]
    while b:
        left.append(sign_at(b,-2))
        right.append(sign_at(b,2))
        a,b = b,negative_remainder(a,b)
    assert len(a) == 1
    L,R = variations(left),variations(right)
    print("q =", q, "degree =", T.degree(), "V(-2), V(2) =", (L,R),
          "distinct roots in (-2,2) =", L-R, flush=True)
```
