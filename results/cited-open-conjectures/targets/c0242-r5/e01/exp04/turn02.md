```python
from itertools import combinations, pairwise
from mpmath import iv

def floor_scaled(endpoint, bits):
    sign, man, exp, _ = endpoint
    return (-man if sign else man) << (exp + bits) if exp + bits >= 0 else (
        (-man if sign else man) >> -(exp + bits))

def cutoff(m):
    # All Fourier coefficients are real cyclotomic integers of degree <= m//2.
    # A nonzero difference of triple sums has absolute norm >= 1, and every
    # conjugate has absolute value <= 12.
    bits = 4*(m//2) + 48
    Q = 1 << bits
    assert Q > 12**(m//2)
    iv.prec = bits + 64
    L, U = [2*Q], [2*Q]
    for j in range(1, m):
        v = 2*iv.cos(iv.pi*j/m)
        a = floor_scaled(v._mpi_[0], bits)
        b = -floor_scaled((-v)._mpi_[0], bits)
        assert 0 <= b-a <= 2
        L.append(a)
        U.append(b)
    L.append(-2*Q)
    U.append(-2*Q)

    gaps = []
    for t in (1, 2, 3):
        radii = [L[min((t*j) % (2*m), (-t*j) % (2*m))] for j in range(m)]
        vals = sorted(x+y+z for start in (1, 2)
                      for x, y, z in combinations(radii[start::2], 3))
        # Equal algebraic sums differ by <= 6 in these rounded coordinates.
        # Conversely, a rounded gap <= 6 implies a true gap <= 12/Q,
        # too small for a nonzero algebraic integer by the norm bound.
        gap = min((b-a for a,b in pairwise(vals) if b-a > 6), default=None)
        gaps.append(None if gap is None else gap-6)
        del vals

    # If both C_h and C_(h-1) match, subtract lambda_(k+1) times the
    # latter equation from the former, where k is the first nonzero
    # Fourier difference. Newton's identities for three radii give k<=3.
    # Compare that leading term to the entire remaining tail.
    def upper_power(a, e):
        v = Q
        while e:
            if e & 1:
                v = (v*a + Q-1) >> bits
            e >>= 1
            if e:
                a = (a*a + Q-1) >> bits
        return v

    def excluded_forever(s):
        r = 15*s+1
        for k, gap in enumerate(gaps, 1):
            if gap is None:
                continue
            denom = 2*Q + L[k]
            tail = 0
            for t in range(k+2, m):
                ratio = ((2*Q + U[t])*Q + denom-1)//denom
                assert 0 <= ratio < Q
                tail += (U[k+1] - L[t])*upper_power(ratio, r)
            if 12*tail >= gap*(L[k]-U[k+1]):
                return False
        return True

    if excluded_forever(273):
        return 273
    lo, hi = 273, 546
    while not excluded_forever(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if excluded_forever(mid):
            hi = mid
        else:
            lo = mid
    return hi

cuts = {}
for m in range(8, 193):
    cuts[m] = cutoff(m)
    if m in (32, 64, 96, 112, 128, 144, 160, 176, 192):
        print("through m", m, "max infinite-tail starting s", max(cuts.values()),
              "finite (s,m) cases remaining beyond turn 1",
              sum(max(0, v-(401 if j <= 112 else 273)) for j,v in cuts.items()),
              flush=True)
print("cutoffs by m=8,...,192 (inclusive):", list(cuts.values()))
```
