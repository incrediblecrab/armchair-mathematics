```python
from math import isqrt
import numpy as np
from sympy import primerange, factorint

N = 100_000_000
B = 20*N + 1

def A(k):
    return k*(5*k+1)//2

# Independently recover both cutoff survivors. Since 20m+1 is 1 mod 4,
# an obstruction requires at least two distinct 3-mod-4 primes of odd
# valuation. At least one of those primes must be at most sqrt(B).
ok = np.ones(N+1, dtype=np.bool_)
for q in primerange(3, isqrt(B)+1):
    if q % 4 != 3:
        continue
    d = q
    while d <= B:
        r = -pow(20, -1, d) % d
        dd = d*q
        rr = -pow(20, -1, dd) % dd
        keep = ok[rr::dd].copy()
        ok[r::d] = False
        ok[rr::dd] = keep       # remove only exact valuation log_q(d)
        d *= q*q
print("independent pair-sum count:", int(ok.sum()), flush=True)
assert ok.sum() == 33_094_039
pairs = int.from_bytes(np.packbits(ok, bitorder="little"), "little")
del ok
missing = (1 << (N+1)) - 4
for x in range(-32, 33):
    missing &= ~(pairs << (2*A(x)))
assert missing.bit_count() == 2

b = isqrt(40*N+1)
index = {A(k): k for k in range(-((b+1)//10), (b-1)//10+1)}
while missing:
    bit = missing & -missing
    n = bit.bit_length()-1
    missing ^= bit

    for x in range(-32, 33):
        v = 20*(n-2*A(x))+1
        assert any(p % 4 == 3 and e % 2 for p, e in factorint(v).items())

    witnesses = []
    for x in (-33, 33):
        m = n-2*A(x)
        for a, y in index.items():
            if m-a in index:
                z = index[m-a]
                terms = (2*A(x), A(y), A(z))
                assert sum(terms) == n
                witnesses.append(((x,y,z), terms))
                break
    assert witnesses
    print("n, residue mod 21, minimum |x|, witnesses with summands:",
          n, n % 21, 33, witnesses)
```
