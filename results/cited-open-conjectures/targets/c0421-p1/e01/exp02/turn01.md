```python
from math import comb, isqrt
from fractions import Fraction
from collections import defaultdict
from sympy import primerange
import numpy as np

def chi(a, p):
    t = pow(a % p, (p - 1) // 2, p)
    assert t in (1, p - 1)
    return 1 if t == 1 else -1

def signs(p, R):
    e = 1
    out = [e]
    for r in range(1, R + 1):
        e *= (1 if r % 2 else -1) * chi(2*r - 1, p)
        out.append(e)
    return out

# Independently recover the signed root product from the bottom and top
# coefficients of 2^r P_r, without using the sign recurrence.
def coefficient_sign(p, r):
    d = r // 2
    s = comb(r, d) * comb(2*r - 2*d, r) * pow(comb(2*r, r), -1, p) % p
    return (-1)**d * chi(s, p)

def evaluate(p, R, end, eps):
    m = (p - 1) // 2
    square = np.zeros(p, dtype=bool)
    x = np.arange(1, m + 1, dtype=np.int64)
    square[x*x % p] = True
    c = np.flatnonzero(~square)[1:].astype(np.int64)
    assert len(c) == m
    a = np.ones_like(c)
    b = a.copy()
    first = np.zeros_like(c)
    HR = m
    for r in range(2, end + 1):
        u = pow(r, -1, p)
        A, B = (2*r - 1)*u % p, (r - 1)*u % p
        a, b = b, ((A*b)*(c if r % 2 == 0 else 1) - B*a) % p
        z = b == 0
        if r <= R:
            assert int(z.sum()) <= r//2 - int(eps[r] == -1), (p, r)
        first[(first == 0) & z] = r
        if r == R:
            HR = int((first == 0).sum())
    live = c[first == 0]
    if not len(live):
        print("COVER CERTIFICATE (p,end,(nonresidue,first zero))",
              p, end, list(zip(c.tolist(), first.tolist())))
    return HR, len(live), int(live[0]) if len(live) else None

bands = defaultdict(lambda: [0]*7)
exact_capacity = []
examples = []
weakest_prefix = weakest_full = None
n_prefix = n_full = prefix_covers = full_covers = checks = 0

for p in map(int, primerange(3, 100001)):
    m = (p - 1)//2
    R = min(m, 1 + isqrt(4*m - 1))
    D = R*R//4
    eps = signs(p, R)
    J = eps.count(-1)
    K = sum(x != y for x, y in zip(eps, eps[1:]))
    L = m - D + J
    assert 2*J >= K
    band = next(t for t in (100, 1000, 10000, 100000) if p <= t)
    row = bands[band]
    for i, v in enumerate((1, R, K, J, int(L > 0), int(L == 0), int(L < 0))):
        row[i] += v
    if D == m:
        exact_capacity.append((p, R, J, K))
    if p <= 5000:
        for r in range(R + 1):
            assert eps[r] == coefficient_sign(p, r), (p, r)
            checks += 1
        end = m if p <= 2000 else R
        HR, Hend, witness = evaluate(p, R, end, eps)
        assert HR >= L
        n_prefix += 1
        prefix_covers += HR == 0
        key = (Fraction(HR, m), p, HR, m)
        weakest_prefix = key if weakest_prefix is None else min(weakest_prefix, key)
        if end == m:
            n_full += 1
            full_covers += Hend == 0
            key = (Fraction(Hend, m), p, Hend, m, witness)
            weakest_full = key if weakest_full is None else min(weakest_full, key)
        if p in (7, 11, 19, 41, 163, 181, 997, 1999, 4999):
            examples.append((p, m, R, D, K, J, L, HR, end, Hend, witness))

print("Disjoint bands by upper endpoint: [#primes, sum R, sum changes, sum J, #L>0, #L=0, #L<0]")
for t in sorted(bands):
    print(t, bands[t])
print("Coefficient sign checks:", checks)
print("D=m: count, #J=0, last five (p,R,J,changes):",
      len(exact_capacity), sum(j == 0 for _, _, j, _ in exact_capacity), exact_capacity[-5:])
print("Prefix: #tested, #covers, minimum (H_R/m,p,H_R,m):",
      n_prefix, prefix_covers, weakest_prefix)
print("Full: #tested, #covers, minimum (H_m/m,p,H_m,m,least survivor):",
      n_full, full_covers, weakest_full)
print("Examples (p,m,R,D,changes,J,L,H_R,end,H_end,least survivor at end):")
for row in examples:
    print(row)
```
