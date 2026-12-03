```python
from math import factorial, isqrt
import sys
sys.set_int_max_str_digits(0)

def f(n, K):
    # Coefficients of P_{n+1,1}(1,t) modulo t^(K+1).
    K = min(K, n)
    c = [1] + [0] * K
    for h in range(1, n + 1):
        u = n + 1 - h
        for j in range(min(h, K), 0, -1):
            c[j] = h*c[j] + u*c[j-1]
        c[0] *= h
    assert c[0] == factorial(n)
    if K == n:
        assert c == c[::-1] and sum(c) == (n+1)**n
    return c

def coeff(x, y, k):
    return sum(x[j]*y[k-j] for j in range(max(0, k+1-len(y)), min(k+1, len(x))))

def terms(F, N, g, k):
    return (coeff(F[N], F[N+g+1], k), coeff(F[N+1], F[N+g], k))

def check(N, g, k, p, q):
    if p < q:
        print("COUNTEREXAMPLE: I=(0,1), J=", (N, N+g),
              "a exponent=", 2*N+g+1-k, "b exponent=", k,
              "positive term=", p, "negative term=", q, "coefficient=", p-q)
        raise SystemExit

F = {n: f(n, n) for n in range(138)}
for g in (1, 2, 3, 4, 8):
    count = zeros = below_edge = equal_edge_interior = 0
    best = None
    for N in range(129):
        S = 2*N + g + 1
        for k in range(S//2+1):
            p, q = terms(F, N, g, k)
            check(N, g, k, p, q)
            d = p-q
            count += 1
            zeros += d == 0
            # Compare d/p with the exact edge gap g/(N+g+1).
            excess = (N+g+1)*d - g*p
            if k == 0:
                assert d == g*factorial(N)*factorial(N+g) and excess == 0
            else:
                below_edge += excess < 0
                equal_edge_interior += excess == 0
                if best is None or d*best[1] < best[0]*p:
                    best = (d, p, N, k)
    d, p, N, k = best
    print("full half-range:", "g", g, "coefficients", count, "zeros", zeros,
          "below edge gap", below_edge, "equal edge gap in interior", equal_edge_interior,
          "smallest interior d/p at (N,k)", (N,k), "floor(10^9 d/p)", 10**9*d//p)

p, q = terms(F, 9, 1, 3)
print("exact sample (N,g,k)=(9,1,3):", p, q, p-q)

for N in (256, 512, 1024, 2048, 4096, 8192):
    K = isqrt(N)
    F = {n: f(n, K+2) for n in (N, N+1, N+2)}
    zeros = below_edge = 0
    for k in range(K+3):
        p, q = terms(F, N, 1, k)
        check(N, 1, k, p, q)
        zeros += p == q
        below_edge += (N+2)*(p-q) < p
        if k == K:
            print("sqrt scale:", "N", N, "k", k,
                  "floor(10^9 N d/p)", 10**9*N*(p-q)//p,
                  "floor(10^9 ((N+2)d/p-1))", 10**9*((N+2)*(p-q)-p)//p,
                  flush=True)
    print("prefix through k =", K+2, "zeros", zeros, "below edge gap", below_edge, flush=True)
```
