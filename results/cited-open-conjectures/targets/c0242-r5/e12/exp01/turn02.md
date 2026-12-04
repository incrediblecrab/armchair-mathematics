```python
from math import comb
from time import monotonic
from itertools import groupby
import numpy as np
from sympy import primerange

n, D = 8217, 8214
K = np.arange(n//2 + 1)
primes = list(reversed(list(primerange(2, D+1))))
fixed = np.zeros(len(K), dtype=bool)
for k in (set(range(39)) | set(range(4093, 4125)) |
          {1369*j+t for j in range(7) for t in range(4)}):
    fixed[min(k, n-k)] = True
initial = fixed.copy()

# b[k+3] = [X^k](1-X)^D modulo p, with three leading zeros.
# Row t at n-k is row 3-t at k since D is even and n=D+3.
def low_row(p):
    u = D
    h = K.copy()
    b = np.ones(len(K), dtype=np.int64)
    while u:
        u, d = divmod(u, p)
        digit = np.zeros(p, dtype=np.int64)
        digit[0] = 1
        for j in range(1, d+1):
            digit[j] = int(digit[j-1])*(d-j+1)*pow(j, -1, p) % p
        b = b * digit[h % p] % p
        h //= p
    b[1::2] = (-b[1::2]) % p
    return np.pad(b.astype(np.int16), (3, 0))

rows = [low_row(p) for p in primes]
for j in (0, len(primes)//2, len(primes)-1):
    p = primes[j]
    for k in (0, 7, 31, 138, 1500, 4079):
        assert rows[j][k+3] == (-1)**k*comb(D,k) % p

present = np.stack([np.logical_or.reduce([b[t:t+len(K)] != 0 for t in range(4)])
                    for b in rows])
counts = present[:, ~fixed].sum(axis=1)
last = np.full(len(primes), -1, dtype=int)

def forced(j, inds):
    p, b = primes[j], rows[j]
    m = len(inds)
    cols = b[inds[:, None] + np.array([3,2,1,0])]
    a = np.empty((1 << m, 4), dtype=np.int32)
    a[0] = 0
    for bit, c in enumerate(cols):
        h = 1 << bit
        a[h:2*h] = a[:h] + c
    a %= p
    radix = np.array([1, p, p*p, p**3], dtype=np.int64)
    keys = a @ radix
    keys.sort()
    # Test every left subset for existence of a matching right subset.
    # No Boolean profile is assumed palindromic.
    need = ((-a[:, ::-1]) % p) @ radix
    loc = keys.searchsorted(need)
    ok = keys[np.minimum(loc, len(keys)-1)] == need
    assert ok[0]
    possible = int(np.bitwise_or.reduce(np.flatnonzero(ok), initial=0))
    return inds[[not ((possible >> i) & 1) for i in range(m)]], int(ok.sum())

def intervals(indices):
    return [(g[0],g[-1]) for _, grp in groupby(enumerate(map(int, indices)),
            lambda z: z[1]-z[0]) for g in [[v for _,v in grp]]]

tic = monotonic()
success = []
tested = 0
while monotonic()-tic < 235:
    avail = np.flatnonzero((counts > 0) & (counts <= 20) & (counts != last))
    if not len(avail):
        break
    j = int(avail[np.argmin(counts[avail])])
    inds = K[present[j] & ~fixed]
    assert len(inds) == counts[j]
    last[j] = len(inds)
    remove, survivors = forced(j, inds)
    tested += 1
    if len(remove):
        fixed[remove] = True
        counts -= present[:, remove].sum(axis=1)
        success.append((primes[j],len(inds),len(remove),survivors))
        if len(success) <= 8 or len(success) % 50 == 0:
            print("step (prime, free pairs, forced-zero pairs, feasible left subsets)",
                  success[-1], "total fixed pairs", int(fixed.sum()), flush=True)

print("joins", tested, "productive", len(success), "fixed pairs", int(fixed.sum()),
      "out of", len(K), "seconds", round(monotonic()-tic, 2))
print("fixed lower-half intervals (both orientations zero):", intervals(K[fixed]))
pending = sorted((int(counts[j]),primes[j]) for j in range(len(primes))
                 if counts[j] > 0 and counts[j] != last[j])
print("cheapest untested (free pairs, prime):", pending[:24])
print("last productive joins:", success[-12:])
```
