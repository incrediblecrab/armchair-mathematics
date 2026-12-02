```python
from fractions import Fraction
from math import comb, isqrt
import numpy as np
from sympy import primerange

# D_r is the product of the roots of Q_r, taken once each.
# sqrt(D_r) is a product of one root from each nonzero +/- pair of P_r.
def D(r):
    j = r // 2
    numerator = comb(2*j, j) * (2*r if r % 2 else 1)
    return Fraction(numerator, comb(2*r, r))

for r in range(1, 257):
    square = r*r if r % 2 else 1
    assert D(r) / D(r-1) == Fraction(square, 2*r-1)

# Thus K contains sqrt(2r-1) for every r <= R. At the auxiliary odd
# prime ell, tau^L acts on this square root by (-1)^v_ell(2r-1).
# Since 2R-1 = 2ell-3, only 2r-1 = ell has negative sign.
# This is a necessary Frobenius filter, not a sufficient one.
aux = list(map(int, primerange(3, 8192)))
def H(ell):
    return ((ell + 1)//4)**2

factor = 4
bound = factor * (2*H(aux[-1]) + 1)
sieve = np.ones((bound+1)//2, dtype=bool)
sieve[0] = False
for q in range(3, isqrt(bound)+1, 2):
    if sieve[q//2]:
        sieve[q*q//2::q] = False
primes = 2*np.flatnonzero(sieve).astype(np.int32) + 1
del sieve

# Search every pair in 2R < p <= 4(2H+1), not just p = 2H+1.
pair_count = sum(int(primes.searchsorted(factor*(2*H(e)+1), side="right"))
                 - int(primes.searchsorted(2*(e-1), side="right")) for e in aux)
pool = primes
candidates = []
last_nonempty = None
for ell in aux:
    R = ell-1
    pool = pool[pool > 2*R]
    if not pool.size:
        break
    last_nonempty = ell
    # Compute (ell/p) by quadratic reciprocity; earlier odd primes
    # have symbol +1 for every p remaining in pool.
    qr = np.zeros(ell, dtype=bool)
    t = np.arange(1, ell, dtype=np.int64)
    qr[t*t % ell] = True
    positive = qr[pool % ell]
    if ell % 4 == 3:
        positive ^= (pool % 4 == 3)
    near = pool[(~positive) & (pool <= factor*(2*H(ell)+1))]
    later = list(map(int, primerange(ell+1, 2*R)))
    for pp in near:
        p = int(pp)
        if all(pow(q, (p-1)//2, p) == 1 for q in later):
            candidates.append((ell, p))
    pool = pool[positive]

print("auxiliary primes:", len(aux), "largest ell:", aux[-1],
      "largest p bound:", bound, "pairs searched:", pair_count)
print("largest ell reached with a nonempty earlier-symbol pool:", last_nonempty)
print("all pairs passing the necessary character filter:", candidates)

# Evaluate the defining Q recurrence on every nonresidue. Track prefix
# hits separately from full-range survivors, and certify one survivor
# by the product of its Q values.
for ell, p in candidates:
    if p > 10000:
        print("deferred full evaluation:", ell, p)
        continue
    s, R, m = (ell-1)//2, ell-1, (p-1)//2
    y = np.array([a for a in range(1, p) if pow(a, m, p) == p-1],
                 dtype=np.int64)
    assert len(y) == m
    prev = np.ones(m, dtype=np.int64)
    cur = prev.copy()
    product = cur.copy()
    multiplicity = np.zeros(m, dtype=np.int32)
    rows = []
    for r in range(1, m):
        inv = pow(r+1, -1, p)
        a, b = (2*r+1)*inv % p, r*inv % p
        lead = (a*y % p) if r % 2 else a
        prev, cur = cur, (lead*cur - b*prev) % p
        product = product*cur % p
        if r+1 <= R:
            hits = (cur == 0)
            rows.append(int(np.count_nonzero(hits)))
            multiplicity += hits
    predicted = [r-s if r>s and (r-s)%2 else 0 for r in range(2, R+1)]
    I = sum(rows)
    distinct = int(np.count_nonzero(multiplicity))
    alive = np.flatnonzero(product)
    witness = (int(y[alive[0]]), int(product[alive[0]])) if alive.size else None
    print(dict(ell=ell, p=p, H=H(ell), rows_2_to_R=rows,
               profile_matches=(rows == predicted and I == distinct),
               I_R=I, W_R=I-distinct, U_R=m-distinct,
               U_m=int(alive.size), witness_c_and_product=witness))
```
