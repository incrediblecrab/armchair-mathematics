```python
from functools import cache
from math import comb

# Dense Z[t], constant coefficient first; [] represents zero.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def add(p, r, sign=1):
    z = p.copy() + [0] * max(0, len(r) - len(p))
    for i, x in enumerate(r):
        z[i] += sign * x
    return trim(z)

def shift(p, d):
    return [0] * d + p if p else []

def times_bin(p, h):
    assert h > 0
    return add(p, shift(p, h), -1)

def div_bin(p, h):
    # Recover the quotient from low degrees, then verify the entire product.
    assert h > 0
    if not p:
        return []
    assert len(p) > h
    z = p[:-h]
    for i in range(h, len(z)):
        z[i] += z[i-h]
    assert times_bin(z, h) == p, ("nonexact division", h, len(p))
    return z

def scan(s, k):
    n, m = 4*s, 2*s

    @cache
    def row(u, v):
        # (q;q)_a Q_(2^u,1^v)[1/(1-q);t], q=t^k.
        a = 2*u + v
        if not a:
            return [1]
        z = []
        if v:
            z = shift(times_bin(row(u, v-1), v), k*(a-1))
        if u:
            single = shift(row(u-1, v+1), k*(a-1))
            double = shift(times_bin(row(u-1, v), k*(a-1)), k*(a-2))
            z = add(z, times_bin(add(single, double), u))
        return z

    # B_j = [P_mu(t)] J_(n-j,1^j)(t^k,t), not the monic-form coefficient.
    B = row(m, 0)
    for j in range(1, s+1):
        a = n-j
        z = times_bin(row(m-j, j), k*a+j)
        # (t;t)_j times the HL vertical-strip Gaussian [m choose j]_t.
        for h in range(m-j+1, m+1):
            z = times_bin(z, h)
        B = div_bin(add(z, times_bin(B, j), -1), k*a)

    A = B
    for _ in range(n):
        A = div_bin(A, 1)
    row.cache_clear()
    assert A
    lo = next(i for i, x in enumerate(A) if x)
    hi = len(A)-1
    neg = [(i,x) for i,x in enumerate(A) if x < 0]
    gaps = A[lo:].count(0)
    mid = (lo+hi)//2
    print(f"s={s} k={k} support_hull=[{lo},{hi}] "
          f"positive={sum(x>0 for x in A)} gaps={gaps} negative={len(neg)} "
          f"endpoints=({A[lo]},{A[hi]}) [t^{mid}]={A[mid]}")
    if neg:
        print("CANDIDATE (lambda,mu,k,d,coefficient):",
              ((3*s,)+(1,)*s, (2,)*m, k, *neg[0]))
    return (len(neg), gaps, sum(x>0 for x in A),
            lo == k*(comb(m,2)+comb(s,2)), hi == k*comb(3*s,2)+2*comb(m,2))

out = [scan(s,k) for s in (4,5,6,8) for k in (2,3,7)]
print("totals: negative, internal zeros, positive =", tuple(map(sum, zip(*(r[:3] for r in out)))))
print("all predicted lower and upper endpoints match:", all(r[3] and r[4] for r in out))
```
