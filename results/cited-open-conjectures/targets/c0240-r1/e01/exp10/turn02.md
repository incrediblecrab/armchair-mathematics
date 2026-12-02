```python
from fractions import Fraction
from math import gcd

def rot(x, s, m):
    return ((x << s) | (x >> (m - s))) & ((1 << m) - 1)

def points(x):
    return [i for i in range(x.bit_length()) if (x >> i) & 1]

def subs(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

def count(m, v, A, E):
    profiles = set()
    for t in range(m):
        a, b = rot(A, t, m), rot(E, t, m)
        for M in subs(a):
            profiles.update((M, N) for N in subs(b ^ M))
    return sum(((1 << v) - v - 1)**M.bit_count() * v**N.bit_count()
               for M, N in profiles)

# With P and E nonempty, let e=|P+T|-|P|, H=Stab(P+T),
# and l=|T+H|/|H|. Kneser gives e >= |H|(l-1); T-T=Q gives
# m <= |H|*(l*(l-1)+1) <= e*e+e+1. Ignoring singleton restrictions
# bounds the ratio by (e*e+e+1)/2**(v*(e-1)+d).
# Thus small expansion, not large horizontal order, is decisive.
best = {}
for m in range(1, 8):
    Q = (1 << m) - 1
    for T in range(1, Q + 1):
        if not all(T & rot(T, z, m) for z in range(m)):
            continue
        for P in range(2, Q + 1, 2):
            U = 0
            for x in points(P):
                U |= rot(T, x, m)
            E, A = Q ^ U, Q & ~(U | T)
            e = U.bit_count() - P.bit_count()
            if not E or e not in (1, 2):
                continue
            assert m <= e*e + e + 1
            for v, d in [(3, 2), (4, 3)]:
                if gcd(v, m) != 1:
                    continue
                K = Q ^ (P | 1)
                n = count(m, v, A, E)
                den = 1 << (v * K.bit_count() + d)
                row = (Fraction(n, den), n, den, m, T, P, A, E, K)
                key = (e, v, m)
                if key not in best or row[0] > best[key][0]:
                    best[key] = row

for key, row in sorted(best.items()):
    r, n, den, m, T, P, A, E, K = row
    print("(expansion,v,m)", key, "best", r, "raw", (n, den),
          "T,P,A,E,K", list(map(points, (T, P, A, E, K))))
print("Uniform ratio ceilings for e>=3 and for e=2,v>=4:",
      Fraction(13, 2**8), Fraction(7, 2**7))
print("e=1: m=3, |P|=1, |T|=2; coprimality forces v>=4.")
print("Exact e=1 peak at v=4; ceiling for v>=5:",
      Fraction(1+3*4, 2**(4+3)), Fraction(1+3*5, 2**(5+3)))
print("P empty, m>1, |B|>=4: m=3, v=7, T={0,1} count and threshold:",
      count(3, 7, 4, 7), 1 << 17)
```
