```python
from itertools import permutations
from math import factorial
import sys

sys.set_int_max_str_digits(0)

def multiply_by_C(p, n, kmax):
    """Multiply by prod_h (h + (n+1-h)t), retaining degrees <= kmax."""
    for h in range(1, n + 1):
        v = n + 1 - h
        out = [h * p[0]]
        out.extend(h * y + v * x for x, y in zip(p, p[1:]))
        if len(p) <= kmax:
            out.append(v * p[-1])
        p = out
    return p

def det3(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    return a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

for q in (4, 8, 12):
    for m in (1, 4):
        s = m*q*q
        I, J = (0, q, 3*q), (s, s + 2*q, s + 3*q)
        D = sum(I) + sum(J)
        K = D // 2
        N = [[i+j for j in J] for i in I]
        C = {n: multiply_by_C([1], n, n) for row in N for n in set(row)}
        for n, p in C.items():
            assert p == p[::-1] and p[0] == factorial(n)
            assert sum(p) == (n+1)**n

        even, odd = [0]*(K+1), [0]*(K+1)
        for perm in permutations(range(3)):
            ns = sorted((N[r][perm[r]] for r in range(3)), reverse=True)
            p = C[ns[0]][:K+1]
            for n in ns[1:]:
                p = multiply_by_C(p, n, K)
            assert len(p) == K+1
            inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
            dest = odd if inversions % 2 else even
            for k, x in enumerate(p):
                dest[k] += x

        c = [x-y for x, y in zip(even, odd)]
        total = [x+y for x, y in zip(even, odd)]
        assert c[0] == det3([[factorial(n) for n in row] for row in N])
        assert 2*sum(c) - (c[K] if D % 2 == 0 else 0) == det3(
            [[(n+1)**n for n in row] for row in N])

        negatives = [k for k, x in enumerate(c) if x < 0]
        if negatives:
            k = negatives[0]
            print("COUNTEREXAMPLE I,J,D,k,c_k:", I, J, D, k, c[k])
        worst = 0
        for k in range(1, K+1):
            if c[k]*total[worst] < c[worst]*total[k]:
                worst = k
        print("q,m,s,D:", (q,m,s,D),
              "half-counts (+,0,-):", (sum(x > 0 for x in c), c.count(0), len(negatives)),
              "strict rise to center:", all(x < y for x,y in zip(c,c[1:])),
              "center mod 1000000007:", c[K] % 1000000007,
              "min det/unsigned-sum (first k, floor ppm):",
              (worst, 10**6*c[worst]//total[worst]), flush=True)
        if (q,m) == (4,1):
            print("Exact midpoint coefficient for I,J,k =", I, J, K, ":", c[K], flush=True)
```
