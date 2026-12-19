```python
from math import factorial, prod
from functools import lru_cache

@lru_cache(maxsize=512)
def entry(n, L):
    p = [1] + [0]*L
    for h in range(1, n+1):
        for k in range(min(h, L), 0, -1):
            p[k] = h*p[k] + (n+1-h)*p[k-1]
        p[0] *= h
    return p

def minor5(m, L):
    d = (m+2)*L
    J = (d, d+1, d+m, d+m+1, d+2*m)
    # dp[mask] is the minor of the first popcount(mask) rows using these columns.
    dp = [[1]+[0]*L]
    for mask in range(1, 32):
        i = mask.bit_count()-1
        v = [0]*(L+1)
        for j in range(5):
            if not (mask >> j) & 1:
                continue
            sign = (-1)**((mask >> (j+1)).bit_count())
            u, w = dp[mask ^ (1 << j)], entry(i+J[j], L)
            for k in range(L+1):
                v[k] += sign*sum(u[h]*w[k-h] for h in range(k+1))
        dp.append(v)
    H = dp[-1]
    assert H[0] == prod(factorial(j) for j in J)*prod(
        y-x for i,x in enumerate(J) for y in J[i+1:])
    return J, 10+sum(J), H

def compact(z):
    if not z:
        return "0"
    factors = []
    if z < 0:
        factors.append("-1")
        z = -z
    for p in range(2, 132):
        e = 0
        while z % p == 0:
            z //= p
            e += 1
        if e:
            factors.append(f"{p}^{e}")
    if z != 1:
        factors.append(str(z))
    return " * ".join(factors)

J, D, H = minor5(8, 11)
print("Target I=0..4, J=", J, "D=", D, flush=True)
print("[a^%d b^11] =" % (D-11), compact(H[11]), flush=True)
print("floor([t^11]H / [t^10]H) =", H[11]//H[10], flush=True)

minors = coefficients = positive = increasing = 0
first_bad = None
for L in range(9, 22, 2):
    for m in range(4, 17):
        J, D, H = minor5(m, L)
        minors += 1
        coefficients += len(H)
        positive += sum(x > 0 for x in H)
        increasing += all(x < y for x,y in zip(H,H[1:]))
        if first_bad is None:
            for k,x in enumerate(H):
                if x < 0:
                    first_bad = (m, L, J, D, k, compact(x))
                    break
print("m=4..16, L=9,11,...,21; minors, directly checked coefficients,"
      " strictly positive coefficients, strictly increasing prefixes:",
      minors, coefficients, positive, increasing)
print("First negative:", first_bad)
```
