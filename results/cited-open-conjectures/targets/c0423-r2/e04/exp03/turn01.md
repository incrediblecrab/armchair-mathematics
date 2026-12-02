```python
from math import isqrt
from sympy import isprime

primes = []
q = 840 * ((1_000_000 - 1) // 840 + 1) + 1
while len(primes) < 12:
    if isprime(q):
        for y in range(1, isqrt(q // 50) + 1):
            x = isqrt(q - 50*y*y)
            if x*x + 50*y*y == q:
                primes.append((q, x, y))
                break
    q += 840
print("First eligible (q,x,y), q=x^2+50y^2:", primes)

# In Z[sqrt(-2)], take both units and either conjugate over each split prime.
pairs = {(a, b) for a in (-3, 3) for b in (-1, 1)}
s = 11
for k, (q, x, y) in enumerate(primes, 1):
    s *= q
    pairs = {(a*x - 2*b*d, a*d + b*x)
             for a, b in pairs for d in (-5*y, 5*y)}
    assert all(a*a + 2*b*b == s for a, b in pairs)
    diag = sum(b % 5 == 0 for a, b in pairs)
    assert len(pairs) == 2**(k+2) and diag == 0
    print("k, signed binary count, diagonal count:", k, len(pairs), diag)

def polynomial_witness(u, v, w):
    if u % 2 == 0:
        u, v = v, u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
    n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
    assert 20*n+2 == u*u+v*v+25*w*w
    return n, (x, y, z)

for k, t in [(0, 22), (1, 22*primes[0][0])]:
    W = isqrt(t)//5
    orbits = slices = 0
    first = None
    for w in range(1, W+1):
        m = t - 25*w*w
        # Both coordinates are +/-1 mod 5; 2*u^2 < m enforces u < v.
        lim = isqrt((m-1)//2)
        count = 0
        for residue in (1, 4):
            for u in range(residue, lim+1, 5):
                v = isqrt(m-u*u)
                if v*v == m-u*u:
                    count += 1
                    if first is None:
                        first = ((u, v, w), polynomial_witness(u, v, w))
        orbits += count
        slices += bool(count)
    print("k, t, W, nonempty w, orbits, r_f, first (f,P) witness:",
          k, t, W, slices, orbits, 16*orbits, first)
```
