```python
from math import gcd, isqrt
from sympy import factorint

B = 840
# For odd z, primitive roots w,w+zu,w+zv are odd, so u,v are even.
# The determinant identity and gcd(B,z)=1 imply B | u*v*(v-u).
vmin, umin = next((v,u) for v in range(4, B+1, 2)
                  for u in range(2, v, 2) if u*v*(v-u) % B == 0)
zmax = (18*B-1)//(vmin*vmin)
print("least even admissible v, witness u, refined z ceiling:", vmin, umin, zmax)

def square_indices(a, q, n):
    return tuple(i for i in range(n)
                 if (t := a+i*q) >= 0 and isqrt(t)**2 == t)

def test(z):
    q = B*z
    triples, starts19 = set(), set()
    for v in range(vmin, isqrt((18*B-1)//z)+1, 2):
        for u in range(2, v, 2):
            if u*v*(v-u) % B:
                continue
            for j in range(2, 19):
                # j*B = 2*w*v + z*v*v, exactly, not just modulo B.
                w, rem = divmod(j*B-z*v*v, 2*v)
                if rem or w <= 0 or gcd(w, q) != 1:
                    continue
                i, rem = divmod(2*w*u+z*u*u, B)
                if rem or not 0 < i < j:
                    continue
                assert (w+z*u)**2 == w*w+q*i
                assert (w+z*v)**2 == w*w+q*j
                triples.add((w,u,v,i,j))
                starts19.update(w*w+q*k for k in range(j-18, 1))
    five = {a for a in starts19 if len(square_indices(a,q,19)) >= 5}
    starts57 = {a-q*k for a in five for k in range(39)}
    best = max((len(square_indices(a,q,57)) for a in starts57), default=None)
    print("z,q,triples,19-windows with >=5,containing 57-windows,max there:",
          z, q, len(triples), len(five), len(starts57), best)
    if five:
        a = min(five)
        print("  example (a,q,19-term square indices):", a,q,square_indices(a,q,19))

for z in range(2, zmax+1):
    f = factorint(z)
    if len(f) == 1 and min(f) > 7:
        test(z)
```
