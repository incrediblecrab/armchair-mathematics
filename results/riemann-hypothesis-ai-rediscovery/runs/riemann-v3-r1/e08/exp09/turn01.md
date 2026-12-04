```python
from fractions import Fraction as F

# A(t) = sum_{k <= t} mu(k)(t-k). On [n,n+1], A(n+v) = A(n)+M(n)v.
last = {2: 19, 3: 12}
N = max(b ** (j + 1) for b, j in last.items())
mu = [1] * (N + 1)
mu[0] = 0
prime = bytearray(b"\x01") * (N + 1)
for p in range(2, N + 1):
    if prime[p]:
        for k in range(p, N + 1, p):
            mu[k] = -mu[k]
        if p*p <= N:
            prime[p*p::p] = bytes((N - p*p)//p + 1)
            for k in range(p*p, N + 1, p*p):
                mu[k] = 0

for b, J in last.items():
    A = M = 0  # Initially A(1), M(0).
    ratios = []
    for j in range(J + 1):
        X = b**j
        L = (b - 1)*X
        S0 = S1 = S2 = 0
        for n in range(X, X + L):
            M += mu[n]
            cell = 6*A + 3*M
            S0 += cell
            S1 += (n-X)*cell + 3*A + 2*M
            S2 += 6*A*A + 6*A*M + 2*M*M
            A += M
        # I0 = integral A, I1 = integral (t-X)A, I2 = integral A².
        I0, I1, I2 = (F(v, 6) for v in (S0, S1, S2))
        slope = 12*(I1 - L*I0/2)/L**3
        intercept = I0/L - slope*L/2
        assert I0 == intercept*L + slope*F(L**2, 2)
        assert I1 == intercept*F(L**2, 2) + slope*F(L**3, 3)
        E = I2 - intercept*I0 - slope*I1
        assert E >= 0
        if (b, X) == (2, 4):
            assert (intercept, slope, E) == (F(1,4), F(-3,2), F(1,12))
            print("[4,8]: intercept, slope, residual integral =", intercept, slope, E)
        ratios.append(E / X**4)
    peak = max(ratios)
    print(f"b={b}, 0≤j≤{J}: exact max of E/X^4 = {peak} at j={ratios.index(peak)}")
    print(f"b={b}, j={J}: E/X^4 = {ratios[-1]}")
```
