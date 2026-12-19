```python
from array import array
from fractions import Fraction
from math import isqrt
from sympy import sieve, sqrt_mod

def count(t):
    B = isqrt(t)
    # Index c is the actual third coordinate on the three-square sphere.
    # c=0 mod 4 leaves 6 mod 8, which is not a sum of two squares.
    assert t % 8 == 6 and B*B < t
    rem = array('Q', ((t-c*c) >> int(c % 2 == 0) for c in range(B+1)))
    D = array('I', [1]) * (B+1)
    D[::4] = array('I', [0]) * (B//4+1)
    for p in sieve.primerange(3, B+1):
        p = int(p)
        a = t % p
        if p % 4 == 3:
            r = pow(a, (p+1)//4, p)
            if r*r % p != a:
                continue
        else:
            r = sqrt_mod(a, p)
            if r is None:
                continue
            r = int(r)
        for start in ((r, p-r) if r else (0,)):
            for c in range(start, B+1, p):
                if not D[c]:
                    continue
                m = rem[c]
                assert m % p == 0
                m //= p
                e = 1
                while m % p == 0:
                    m //= p
                    e += 1
                rem[c] = m
                if p % 4 == 1:
                    D[c] *= e+1
                elif e % 2:
                    D[c] = 0

    r3 = rf = nonempty = 0
    first = None
    for c, d in enumerate(D):
        if not d:
            continue
        m = rem[c]  # 1 or a prime larger than B
        if m % 4 == 3:
            continue
        assert m % 4 == 1
        d *= 1 if m == 1 else 2
        signed = (1 if c == 0 else 2) * 4*d
        r3 += signed
        if c % 5 == 0:
            assert c > 0 and signed % 16 == 0
            rf += signed
            nonempty += 1
            if first is None:
                first = c//5

    assert r3 % 12 == 0 and rf % 16 == 0
    h = r3//12
    print("t, W, nonempty w, orbits, r_f, h, exact R:",
          t, B//5, nonempty, rf//16, rf, h, 1-Fraction(5*rf, 12*h))
    if first is not None:
        w = first
        m = t-25*w*w
        for u in range(1, isqrt((m-1)//2)+1):
            v = isqrt(m-u*u)
            if v*v != m-u*u:
                continue
            U, V = (u, v) if u % 2 else (v, u)
            U *= 1 if U % 5 == 1 else -1
            V *= 1 if V % 5 == 1 else -1
            x, y, z = (U-1)//10, (V+5*w-1)//10, (V-5*w-1)//10
            n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
            assert 20*n+2 == t == u*u+v*v+25*w*w
            print("least w witness (u,v,w); n and (x,y,z):", (u,v,w), n, (x,y,z))
            break
        else:
            raise AssertionError("nonempty slice without an explicit pair")
    return rf

assert count(22) == 0
assert count(22*1025641) == 3808
count(22*1025641*1030681)
```
