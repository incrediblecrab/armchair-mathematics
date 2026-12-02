```python
from math import comb, factorial, prod

def det(A):
    A = [row[:] for row in A]
    n = len(A)
    sign = prev = 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j], rem = divmod(pivot*A[i][j] - A[i][k]*A[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*A[-1][-1]

def interpolate(values):
    newton = []
    for k in range(len(values)):
        q, rem = divmod(values[0], factorial(k))
        assert rem == 0
        newton.append(q)
        values = [b-a for a, b in zip(values, values[1:])]
    g = [newton[-1]]
    for k in reversed(range(len(newton) - 1)):
        g = ([newton[k] - k*g[0]] +
             [g[j-1] - k*g[j] for j in range(1, len(g))] + [g[-1]])
    return g

for m, d in [(3,4), (3,6), (5,4), (5,6), (7,4)]:
    I = [d*u + e for u in range(m) for e in (0,1)]
    J = [i+1 for i in I]
    D = sum(I) + sum(J)
    H = D//2
    orders = {i+j for i in I for j in J}

    def minor(moment):
        vals = {n: moment(n) for n in orders}
        return det([[vals[i+j] for j in J] for i in I])

    def paired(n, z):
        return ((n+1)//2 if n % 2 else 1) * prod(
            h*(n+1-h) + (n+1-2*h)**2*z for h in range(1, n//2+1))

    g = interpolate([minor(lambda n: paired(n, z)) for z in range(H+1)])
    B = [[prod(range(1, d*(u+v)+2, 2))**2 for v in range(m)] for u in range(m)]
    assert g[H] == -det(B)**2 < 0

    c = [sum(g[j]*comb(D-2*j, k-j) for j in range(min(k, D-k)+1))
         for k in range(D+1)]
    assert c == c[::-1]
    # Check every reconstructed coefficient together at an independent point
    # using the original, unpaired factors from (8.4).
    assert sum(v*2**k for k, v in enumerate(c)) == minor(
        lambda n: prod(h + 2*(n+1-h) for h in range(1, n+1)))

    neg = [k for k, v in enumerate(c) if v < 0]
    print(f"(m,d)={m,d} D={D} k_center={H} "
          f"ordinary(+/0/-)={sum(v>0 for v in c)}/{c.count(0)}/{len(neg)} "
          f"symmetric_negative={sum(v<0 for v in g)} "
          f"strictly_increasing_to_center={all(c[k]<c[k+1] for k in range(H))}")
    print("central =", c[H])
    if c[H] >= -g[H]:
        print("floor(log10(central/abs(top_symmetric))) =",
              len(str(c[H]//(-g[H]))) - 1)
    if neg:
        k = neg[0]
        print("CERTIFICATE:", "I =", I, "J =", J,
              "a exponent =", D-k, "b exponent =", k, "coefficient =", c[k])
```
