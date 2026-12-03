```python
from functools import cache
from math import comb, isqrt
from sympy import divisors, primerange

@cache
def B(n):
    return comb(2*n, n)

def exact(a, b):
    x, r = divmod(a, b)
    assert r == 0, (a, b, r)
    return x

@cache
def root_volume(n):
    # In kP, the positive and negative coordinates have equal sum j <= k.
    counts = [1]
    for j in range(1, n+1):
        shell = sum(comb(n+1, a)*comb(n+1-a, b) *
                    comb(j-1, a-1)*comb(j-1, b-1)
                    for a in range(1, min(n, j)+1)
                    for b in range(1, min(n+1-a, j)+1))
        counts.append(counts[-1] + shell)
    numerator = [sum((-1)**i * comb(n+1, i) * counts[k-i]
                     for i in range(k+1)) for k in range(n+1)]
    assert numerator == [comb(n, i)**2 for i in range(n+1)]
    return sum(numerator)

def test(p, h):
    q = p**h
    n, m = q-1, q//p
    ds = sorted(map(int, divisors(n)), reverse=True)
    E, T = B(n), p*B(m-1)
    target = {l: B(n//l) for l in ds if l > 1}
    if q <= 32:
        assert E == root_volume(n) and T == p*root_volume(m-1)
        assert all(v == root_volume(n//l) for l, v in target.items())

    # N[d] is the number of orbits whose stabilizer projects onto C_d.
    K = exact(E+n*T, q)
    N = {}
    for d in ds:
        fixed = K if d == 1 else target[d]
        accounted = sum((n//j)*v for j, v in N.items() if j % d == 0)
        N[d] = exact(fixed-accounted, n//d)
        assert N[d] >= 0, (q, d, N[d])

    # Split the projected orbits between translation kernels of size 1 and p.
    a, r = divmod(exact(T, m), p-1)
    assert N[1] >= 2*exact(comb(n, m), n) >= a
    if p > 2:
        assert N[p-1] >= n//(p-1) >= r
    cert = {(1, d): v for d, v in N.items()}
    for d, count in [(1, a), (p-1, r)]:
        if count:
            cert[1, d] -= count
            cert[p, d] = cert.get((p, d), 0) + count
    cert = {key: v for key, v in cert.items() if v}
    assert all(v > 0 and (u == 1 or (u == p and (p-1) % d == 0))
               for (u, d), v in cert.items())
    assert sum(v*exact(q*n, u*d) for (u,d),v in cert.items()) == E
    assert sum(v*exact(q*(u-1), u*d) for (u,d),v in cert.items()) == T
    assert all(sum(v*(n//d) for (u,d),v in cert.items() if d % l == 0) == z
               for l,z in target.items())
    if q in (4, 8, 9, 25):
        print(f"q={q}: E={E}, T={T}, multiplier marks={target}, "
              f"orbit multiplicities (u,d)={cert}")
    return q, r

bound = 8192
results = []
for p in map(int, primerange(2, isqrt(bound)+1)):
    h = 2
    while p**h <= bound:
        results.append(test(p, h))
        h += 1
print("Exactly verified q:", sorted(q for q,r in results))
print("Total:", len(results), "using a nonzero remainder:", sum(r != 0 for q,r in results))
```
