```python
from fractions import Fraction
from math import factorial, prod

K = 36
ranks = (24, 30, 36)
N = 2 * max(ranks) - 1
one = [1] + [0] * K

def moment(n):
    v = one.copy()
    for h in range(1, n + 1):
        c = n + 1 - h
        for k in range(min(h, K), 0, -1):
            v[k] = c * v[k] + h * v[k - 1]
        v[0] *= c
    assert v[0] == factorial(n)
    return v

prev = [one] * (N + 3)
cur = [moment(n) for n in range(N + 1)]
targets = {}
divisions = 0

for r in range(2, max(ranks) + 1):
    nxt = []
    for s in range(len(cur) - 2):
        a, b, c = cur[s:s + 3]
        d = prev[s + 2]
        assert d[0] > 0
        v = []
        for k in range(K + 1):
            ac = sum(a[i] * c[k - i] for i in range(k + 1))
            bb = 2 * sum(b[i] * b[k - i] for i in range((k + 1) // 2))
            if k % 2 == 0:
                bb += b[k // 2] ** 2
            known = sum(v[i] * d[k - i] for i in range(k))
            x, rem = divmod(ac - bb - known, d[0])
            assert rem == 0, (r, s, k, rem)
            divisions += 1
            v.append(x)
        assert v[0] == prod(factorial(i) * factorial(s + i) for i in range(r))
        nxt.append(v)
        if r in ranks and s in (0, 1):
            targets[r, s] = v
    prev, cur = cur, nxt

# Independent check: at q=p all omitted terms vanish modulo p^(K+1).
# The factorial constant determinants are units modulo p, so no pivoting is needed.
p = 1009
mod = p ** (K + 1)
m = [prod(n + 1 - h + h * p for h in range(1, n + 1)) % mod
     for n in range(N + 1)]
R = max(ranks)
for s in (0, 1):
    A = [[m[s + i + j] for j in range(R)] for i in range(R)]
    det = 1
    for t in range(R):
        pivot = A[t][t]
        det = det * pivot % mod
        r = t + 1
        if r in ranks:
            v = targets[r, s]
            assert det == sum(x * p**k for k, x in enumerate(v)) % mod, (r, s)
        inv = pow(pivot, -1, mod)
        for i in range(t + 1, R):
            w = A[i][t] * inv % mod
            for j in range(t + 1, R):
                A[i][j] = (A[i][j] - w * A[t][j]) % mod

print("Exact coefficient divisions:", divisions, "; independent determinant checks:", len(targets))
for (r, s), v in sorted(targets.items()):
    lo = (r + 1) // 2
    window = v[lo:r + 1]
    print(f"r={r} s={s} k={lo}..{r}:",
          "positive/zero/negative =", tuple(sum((x > 0) - (x < 0) == sign for x in window)
                                             for sign in (1, 0, -1)),
          "strictly increasing =", all(x < y for x, y in zip(window, window[1:])),
          "endpoint residues mod 1000000007 =", (window[0] % 1000000007, window[-1] % 1000000007))
    for k in range(lo, r + 1):
        if v[k] < 0:
            print("NEGATIVE (r,s,k,value):", (r, s, k, v[k]))
v = targets[24, 0]
print("Exact [q^12]H[24,0] / H[24,0](0) =", Fraction(v[12], v[0]))
```
