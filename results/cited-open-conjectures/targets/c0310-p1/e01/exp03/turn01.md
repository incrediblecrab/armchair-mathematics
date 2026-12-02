```python
from math import comb, factorial, prod

def hankel_det(moments, r):
    A = [moments[i:i+r] for i in range(r)]
    sign, prev = 1, 1
    for k in range(r - 1):
        if A[k][k] == 0:
            t = next((i for i in range(k + 1, r) if A[i][k]), None)
            if t is None:
                return 0
            A[k], A[t] = A[t], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, r):
            for j in range(k + 1, r):
                A[i][j], rem = divmod(pivot*A[i][j] - A[i][k]*A[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*A[-1][-1]

def g(n, u):
    N = n + 1
    middle = N//2 if n % 2 else 1
    return middle * prod(h*(N-h) + (N-2*h)**2*u for h in range(1, n//2 + 1))

def interpolate(values):
    # Newton forward differences at 0,1,..., then convert to monomial coefficients.
    diffs, newton = values[:], []
    for j in range(len(values)):
        c, rem = divmod(diffs[0], factorial(j))
        assert rem == 0
        newton.append(c)
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    p = [newton[-1]]
    for j in range(len(newton) - 2, -1, -1):
        p = ([newton[j] - j*p[0]]
             + [p[i-1] - j*p[i] for i in range(1, len(p))]
             + [p[-1]])
    return p

def direct(n, a, b):
    return prod(h*a + (n+1-h)*b for h in range(1, n+1))

results = []
for r in (6, 10, 14):
    for s in (1, 3, 7):
        D = r*(s+r-1)
        m = D//2
        ns = range(s, s+2*r-1)
        gamma = interpolate([hankel_det([g(n, u) for n in ns], r)
                             for u in range(m+1)])
        assert gamma[0] == prod(factorial(i)*factorial(s+i) for i in range(r))
        for a, b in ((-1, 1), (2, 1)):
            original = hankel_det([direct(n, a, b) for n in ns], r)
            assert original == sum(c*(a+b)**(D-2*j)*(a*b)**j
                                   for j, c in enumerate(gamma))

        triple = []
        for k in (m, m-1, m-2):
            c = sum(gamma[j]*comb(D-2*j, k-j) for j in range(k+1))
            triple.append(c)
            results.append((c, r, s, k))
        print(f"r={r} s={s} D={D} top_gamma_sign={(gamma[m]>0)-(gamma[m]<0)}")
        print("coefficients (center, one below, two below):", *triple)
        if r == 6 and s == 1:
            print("top_gamma =", gamma[m])
        if gamma[m] < 0 and triple[0] >= -gamma[m]:
            e = len(str(triple[0] // -gamma[m])) - 1
            print(f"10^{e} <= center/abs(top_gamma) < 10^{e+1}")

print("positive, zero, negative:", *(sum((c>0)-(c<0) == sign for c, *_ in results)
                                        for sign in (1, 0, -1)))
print("minimum (coefficient, r, s, exponent of a):", min(results))
```
