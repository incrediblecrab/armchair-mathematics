```python
from math import factorial, prod
from hashlib import sha256

def det(A):
    A = [row[:] for row in A]
    sign, prev = 1, 1
    for k in range(len(A) - 1):
        p = next((i for i in range(k, len(A)) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, len(A)):
            for j in range(k + 1, len(A)):
                v = pivot*A[i][j] - A[i][k]*A[k][j]
                A[i][j], rem = divmod(v, prev)
                assert rem == 0
        prev = pivot
    return sign*A[-1][-1]

def grid(q, d):
    I = [q*i for i in range(5)]
    J = [q*(d+j)-1 for j in range(5)]
    D = sum(I) + sum(J)
    m = D//2
    ns = [q*(d+s)-1 for s in range(9)]

    def hankel(v):
        return det([[v[i+j] for j in range(5)] for i in range(5)])

    # Pair h with n+1-h, then set S=a+b=1 and z=ab.
    pairs = [[(h*(n+1-h), (n+1-2*h)**2)
              for h in range(1, n//2+1)] for n in ns]
    middle = [(n+1)//2 if n % 2 else 1 for n in ns]
    values = [hankel([u*prod(A+B*z for A, B in factors)
                      for u, factors in zip(middle, pairs)])
              for z in range(m+1)]

    newton = []
    for r in range(m+1):
        v, rem = divmod(values[0], factorial(r))
        assert rem == 0
        newton.append(v)
        values = [y-x for x, y in zip(values, values[1:])]

    g = [newton[-1]]
    for j in reversed(range(m)):
        g = [newton[j]-j*g[0]] + [x-j*y for x, y in zip(g, g[1:])] + [g[-1]]

    # Undo S=1: H(t) = sum_j g[j] * t**j * (1+t)**(D-2*j).
    half = [0]*(m+1)
    for j, v in enumerate(g):
        b = 1
        for k in range(j, m+1):
            half[k] += v*b
            b = b*(D-j-k)//(k-j+1)
    c = half + (half[::-1] if D % 2 else half[-2::-1])

    # Independent checks using the original, unpaired product (8.4).
    for t in (0, 1, -2):
        direct = hankel([prod(h+(n+1-h)*t for h in range(1, n+1)) for n in ns])
        assert sum(v*t**k for k, v in enumerate(c)) == direct
    return I, J, D, c

I, J, D, c = grid(3, 32)
m = D//2
print("I, J, D:", I, J, D)
print("positive, zero, negative:", sum(x>0 for x in c), c.count(0), sum(x<0 for x in c))
print("strict increases to middle:", sum(c[k]<c[k+1] for k in range(m)), "of", m)
print("minimum at:", [k for k,v in enumerate(c) if v==min(c)])
print("target k =", m, "exact coefficient =", c[m])
print("sha256 of comma-separated decimal coefficients in ascending order:",
      sha256(",".join(map(str,c)).encode("ascii")).hexdigest())
if any(x<0 for x in c):
    k = next(k for k,x in enumerate(c) if x<0)
    print("witness: a exponent, b exponent, coefficient:", D-k, k, c[k])
```
