```python
from random import Random
from sympy import factorint

# A diagonal restriction: retain the same binary linear subspace S of the
# alphabet at every point. Compute the dimension of all surviving codewords.
def field(k):
    q = 1 << k
    for modulus in range(q + 1, 2*q, 2):
        def mul(a, b):
            c = 0
            while b:
                if b & 1:
                    c ^= a
                a <<= 1
                if a & q:
                    a ^= modulus
                b >>= 1
            return c
        def power(a, n):
            t = 1
            while n:
                if n & 1:
                    t = mul(t, a)
                a = mul(a, a)
                n >>= 1
            return t
        if power(2, q-1) == 1 and all(power(2, (q-1)//p) != 1 for p in factorint(q-1)):
            return mul, power, modulus

def kernel_dim(k, points, obstruction, mul):
    pivots = {}
    for x in points:
        rows = [0]*k
        t = 1
        for j in range(k):
            for b in range(k):
                z = obstruction(mul(t, 1 << b))
                for i in range(k):
                    rows[i] |= ((z >> i) & 1) << (j*k+b)
            t = mul(t, x)
        for row in rows:
            while row:
                h = row.bit_length()-1
                if h not in pivots:
                    pivots[h] = row
                    break
                row ^= pivots[h]
    return k*k-len(pivots)

for k in range(2,17):
    q, d = 1 << k, k//2
    mul, power, modulus = field(k)
    if k % 2 == 0:
        s = 1 << d
        # k points of the subfield and their multiples by a primitive element.
        B = [0] + [power(2,(s+1)*j) for j in range(k-1)]
        E = set(B) | {mul(2,b) for b in B}
        for x in range(q):
            if len(E) == 2*k:
                break
            E.add(x)
        nullity = kernel_dim(k, sorted(E), lambda z: power(z,s)^z, mul)
        assert nullity == d
        print("subfield construction:", k, hex(modulus), "kernel dimension", nullity)
    else:
        rng = Random(k)
        for trial in range(100):
            E = rng.sample(range(q), 2*k)
            nullity = kernel_dim(k, E, lambda z: z >> d, mul)
            if nullity == d:
                break
        print("binary span test:", k, hex(modulus), "kernel dimension", nullity,
              "after", trial+1, "point sets")
```
