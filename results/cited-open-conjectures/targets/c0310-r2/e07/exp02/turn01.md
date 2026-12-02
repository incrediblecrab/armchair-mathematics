```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import combinations
import numpy as np

def scan(N):
    K = 10
    L = factorial(2*N - 2)
    fac = [factorial(i) for i in range(N)]
    C = []
    for n in range(2*N - 1):
        p = [1] + [0]*K
        for h in range(1, n + 1):
            w = (n + 1 - h)*(L // h)
            for k in range(min(h, K), 0, -1):
                p[k] += w*p[k-1]
        C.append(p)  # C_n(1,Lt)/n! through degree 10

    H = [np.array([[comb(i+j, i)*C[i+j][k] for j in range(N)]
                   for i in range(N)], dtype=object) for k in range(K+1)]
    Q = np.array([[(-1)**(i-j)*comb(i, j) if i >= j else 0
                   for j in range(N)] for i in range(N)], dtype=object)
    eye = np.eye(N, dtype=object)
    B = Q.T @ Q
    assert np.array_equal(H[0] @ B, eye)
    A = [B]
    for k in range(1, K+1):
        S = np.zeros_like(B)
        tr = 0
        for h in range(1, k+1):
            T = H[h] @ A[k-h]
            S += T
            tr += h*int(T.trace())
        # Jacobi: d' = tr(H' adj(H)); H adj(H) = d I.
        d, rem = divmod(tr, k)
        assert rem == 0
        Ak = B @ (d*eye - S)
        assert np.array_equal(Ak, Ak.T)
        assert np.array_equal(H[0] @ Ak + S, d*eye)
        A.append(Ak)

    pairs = list(combinations(range(1, N-1), 2))
    factors = [prod(fac)//f for f in fac]
    neg = zero = pos = increases = 0
    first = None
    for u, v in pairs:
        sign = (-1)**(u+v)
        scale = factors[u]*factors[v]
        c = []
        for k in range(K+1):
            z, rem = divmod(sign*int(A[k][v,u])*scale, L**k)
            assert rem == 0
            c.append(z)
        assert c[0] == scale*sum(comb(j,u)*comb(j,v) for j in range(v,N))
        for k in range(1,K+1):
            neg += c[k] < 0
            zero += c[k] == 0
            pos += c[k] > 0
            increases += c[k] > c[k-1]
            if c[k] < 0 and first is None:
                first = (N, u, v, N*(N-1)-u-v, k, c[k])
        if (u,v) == (1,2):
            print("sample N,u,v =", (N,u,v), "c0/factorial_scale =", c[0]//scale,
                  "c1/c0 =", Fraction(c[1],c[0]),
                  "c10 mod 1000000007 =", c[10] % 1000000007)
    print("N, minors, positive, zero, negative, strict increases =",
          N, len(pairs), pos, zero, neg, increases, flush=True)
    if first is not None:
        print("counterexample (N,deleted row,deleted column,D,k,[a^(D-k)b^k]) =",
              first, flush=True)

for N in (28,36):
    scan(N)
```
