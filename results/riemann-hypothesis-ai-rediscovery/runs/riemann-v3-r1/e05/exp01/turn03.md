```python
from fractions import Fraction
from itertools import accumulate

N = 2**17 - 1
mu = [0] * (N + 1)
mu[1] = 1
composite = bytearray(N + 1)
primes = []
for n in range(2, N + 1):
    if not composite[n]:
        primes.append(n)
        mu[n] = -1
    for p in primes:
        k = n * p
        if k > N:
            break
        composite[k] = 1
        if n % p == 0:
            break  # mu[k] = 0 since p^2 divides k
        mu[k] = -mu[n]
M = list(accumulate(mu))

# For f(0)=0, the first difference of sum_{d<=n} f(n//d)
# equals sum_{d|n} (f(n//d) - f(n//d - 1)).
def floor_sum(f):
    inc = [0] * (N + 1)
    for k in range(1, N + 1):
        diff = f[k] - f[k - 1]
        if diff:
            for n in range(k, N + 1, k):
                inc[n] += diff
    return list(accumulate(inc))

assert floor_sum(M)[1:] == [1] * N
A = list(map(abs, M))
F = floor_sum(A)
T = [1 + f - a for f, a in zip(F, A)]  # triangle bound on the d>=2 recurrence
print("X  B(X)  sum_[X,2X) T(n)^2")
for j in range(17):
    X = 2**j
    B = sum(v*v for v in M[X:2*X])
    U = sum(v*v for v in T[X:2*X])
    assert B <= U
    if X >= 2:
        assert all(T[n] >= 1 + (n+1)//2 for n in range(X, 2*X))
    print(X, B, U)
    if j == 16:
        print("last block: B/X^2 =", Fraction(B, X**2),
              "triangle-square/X^3 =", Fraction(U, X**3))
```
