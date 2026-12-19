```python
from collections import Counter, defaultdict
from math import isqrt
from sympy import primerange
import numpy as np

primes = list(map(int, primerange(3, 100001)))
stats = {}
extra = Counter()
for p in primes:
    m = p // 2
    R = min(m, 1 + isqrt(4*m - 1))
    e, J = 1, 0
    for r in range(1, R + 1):
        e *= (1 if r & 1 else -1) * (1 if pow(2*r-1, m, p) == 1 else -1)
        J += e == -1
    D = R*R // 4
    stats[p] = R, D, J, m-D+J
    k = R
    while k < m and k*k//4 - J < m:
        k += 1
        e *= (1 if k & 1 else -1) * (1 if pow(2*k-1, m, p) == 1 else -1)
        J += e == -1
    extra[k-R if k*k//4 - J >= m else "never by m"] += 1
print("Extra rows beyond R before D-J first permits coverage:", dict(extra), flush=True)

# A_r = r! Q_r(c). All factorials are units for r <= m.
# Evaluate one c per prime, recording the first zero or 0 for a full survivor.
def first_zeros(ps, cs):
    p = np.array(ps, dtype=np.int64)
    c = np.array(cs, dtype=np.int64)
    m = p // 2
    idx = np.arange(len(p))
    a = np.ones_like(p)
    b = a.copy()
    hit = np.zeros_like(p)
    out = hit.copy()
    last = int(m.max())
    for lo in range(2, last + 1, 128):
        hi = min(last, lo + 127)
        for r in range(lo, hi + 1):
            t = (2*r - 1)*b
            if not r & 1:
                t *= c
            a, b = b, (t - (r-1)**2*a) % p
            np.copyto(hit, r, where=(hit == 0) & (b == 0) & (r <= m))
        out[idx] = hit
        keep = (hit == 0) & (m > hi)
        if not keep.any():
            break
        idx, p, c, m, a, b, hit = (v[keep] for v in (idx, p, c, m, a, b, hit))
    return out.tolist()

pending = primes[:]
start = dict.fromkeys(primes, 2)
failures = defaultdict(list)
witness = {}
covers = []
while pending:
    ps, cs = [], []
    for p in pending:
        c = start[p]
        while c < p and pow(c, p//2, p) != p-1:
            c += 1
        if c == p:
            assert len(failures[p]) == p//2
            covers.append(p)
            print("COUNTEREXAMPLE p, complete (nonresidue, zero row) certificate:",
                  p, failures[p], flush=True)
        else:
            ps.append(p)
            cs.append(c)
            start[p] = c + 1
    pending = []
    if ps:
        for p, c, r in zip(ps, cs, first_zeros(ps, cs)):
            if r:
                failures[p].append((c, r))
                pending.append(p)
            else:
                witness[p] = c

assert len(witness) + len(covers) == len(primes)
print("Full witnesses, covers, witnesses among sign-inconclusive primes:",
      len(witness), len(covers), sum(stats[p][3] <= 0 for p in witness))
print("Rank of least full witness among ascending nonresidues, histogram:",
      sorted(Counter(len(failures[p])+1 for p in witness).items()))

def exact_prefix(p, R):
    m = p//2
    square = np.zeros(p, dtype=bool)
    x = np.arange(m+1, dtype=np.int64)
    square[x*x % p] = True
    c = np.flatnonzero(~square)
    assert len(c) == m
    a, b = np.ones_like(c), np.ones_like(c)
    live = np.ones(m, dtype=bool)
    for r in range(2, R+1):
        u = pow(r, -1, p)
        a, b = b, (((2*r-1)*u % p)*b*(1 if r & 1 else c) - ((r-1)*u % p)*a) % p
        live &= b != 0
    return int(live.sum())

# Independently verify selected witnesses using unscaled Q_r, including
# their product over the entire conjectured range.
def certificate(p, c):
    m = p//2
    a = b = prod = 1
    for r in range(2, m+1):
        a, b = b, ((2*r-1)*b*(1 if r & 1 else c) - (r-1)*a)*pow(r, -1, p) % p
        prod = prod*b % p
    assert pow(c, m, p) == p-1 and prod != 0
    return prod

worst = min(primes, key=lambda p: stats[p][3])
balanced = max(p for p in primes if stats[p][1] == p//2)
examples = {13, worst, balanced, primes[-1]}
if witness:
    examples.add(max(witness, key=lambda p: (len(failures[p]), p)))
print("Examples: (p,m,R,D,J,lower bound,exact H_R,least full witness,product of all Q_r at witness mod p)")
for p in sorted(examples & witness.keys()):
    R, D, J, L = stats[p]
    c = witness[p]
    print((p, p//2, R, D, J, L, exact_prefix(p, R), c, certificate(p, c)))
```
