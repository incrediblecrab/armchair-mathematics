```python
from math import isqrt
from sympy import isprime, primerange

qs = []
for q in range(1 + 840 * ((1_000_000 - 1)//840 + 1), 10_000_000, 840):
    if isprime(q):
        for y in range(1, isqrt(q//50) + 1):
            x = isqrt(q - 50*y*y)
            if x*x + 50*y*y == q:
                qs.append((q, x, y))
                break
    if len(qs) == 64:
        break
assert len(qs) == 64
print("q_64 and its (x,y):", qs[-1])

# A positive certificate needs only one off-diagonal orbit. For odd w,
# m = t - 25*w^2 is 5 mod 8. When m is prime, 2^((m-1)/4) is a square
# root of -1 mod m. Even for composite m we accept only an exact identity.
small_primes = tuple(map(int, primerange(7, 500)))
def witness(t):
    for w in range(3, min(30_000, isqrt(t)//5) + 1, 6):
        m = t - 25*w*w
        if any(m % p == 0 and m != p for p in small_primes):
            continue
        r = pow(2, (m-1)//4, m)
        if r*r % m != m-1:
            continue
        a, b = m, min(r, m-r)
        while b*b > m:
            a, b = b, a % b
        c = isqrt(m-b*b)
        if c*c != m-b*b:
            continue
        u, v = sorted((b, c))
        assert 0 < u < v and u*u + v*v + 25*w*w == t
        U, V = (u, v) if u % 2 else (v, u)
        U = U if U % 5 == 1 else -U
        V = V if V % 5 == 1 else -V
        x, y, z = (U-1)//10, (V+5*w-1)//10, (V-5*w-1)//10
        n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
        assert 20*n+2 == t
        return (u, v, w), (x, y, z), n
    return None

t = 22
found, missing = [], []
for k, (q, _, _) in enumerate(qs, 1):
    t *= q
    if k < 3:
        continue  # These already have exhaustive counts.
    hit = witness(t)
    if hit is None:
        missing.append(k)
        continue
    (u, v, w), xyz, n = hit
    found.append((k, w))
    if k in (3, 4):
        print("k, t, positive f witness, n, P witness:", k, t, (u,v,w), n, xyz)
print("certified prefixes k=3..64:", len(found), "missing:", missing)
print("w in increasing order of certified k:", [w for k,w in found])
print("largest witness w and its k:", max((w,k) for k,w in found))
print("decimal digits of t_64:", len(str(t)))
```
