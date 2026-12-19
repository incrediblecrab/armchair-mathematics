```python
from itertools import combinations
from math import comb, gcd
import numpy as np

def test(n):
    m = n // 2
    Q = [(r, y) for r in range(2) for y in range(n)]
    units = [s for s in range(1, n) if gcd(s, n) == 1]
    seen = set()
    tested = bad = residual = minimizers = 0
    minimum = witness = None
    # Even the sum of ALL size-n coefficients fits in int64.
    assert comb(2*n + 1, n) <= np.iinfo(np.int64).max

    for tail in combinations(Q[1:], 3):
        F = ((0, 0),) + tail
        if F in seen:
            continue
        # Core symmetries used: translations and (x,y) -> (x,s*y).
        orbit = {
            tuple(sorted((r ^ a, s*(y-b) % n) for r, y in F))
            for a, b in F for s in units
        }
        seen.update(orbit)
        # Each unanchored core contains four quotient positions.
        mult, rem = divmod(len(orbit)*len(Q), 4)
        assert rem == 0

        # D[j,i,h] counts actual j-subsets with sum (i,h) in C_n^2.
        D = np.zeros((n+1, n, n), dtype=np.int64)
        D[0, 0, 0] = 1
        used = 0
        for r, y in F:
            for x in range(r, n, 2):
                k = min(n, used+1)
                D[1:k+1] += np.roll(D[:k], (x, y), axis=(1, 2))
                used += 1
        assert int(D[n].sum()) == comb(2*n, n)
        assert int(D[n-1].sum()) == comb(2*n, n-1)
        core_N = int(D[n, 0, 0])

        colour = {(r, y % 2): y for r, y in F}
        exceptional = False
        if m % 2 == 0 and len(colour) == 4:
            b = colour[0, 0]
            du = (colour[1, 0] - b) % n
            dv = (colour[1, 1] - colour[0, 1]) % n
            w = (colour[0, 1] - b) % n
            # K intersects the vertical axis in <2*du, dv-du> = <d>.
            d = gcd(n, 2*du, dv-du)
            h = d // gcd(d, w)
            exceptional = h == n
            if exceptional:
                assert core_N == 0 and du == dv and 2*du % n == 0
                inv = pow(w, -1, n)

        for r, y in Q:
            if (r, y) in F:
                continue
            coeff = D[n-1, (-r) % n::2, (-y) % n]
            # For r=1 the slice starts at n-1, so check the whole parity class.
            v = int(coeff[0])
            assert np.all(D[n-1, r::2, (-y) % n] == v)
            N = core_N + v
            weight = mult*m
            tested += weight
            if exceptional:
                eta = ((y-b-du*r)*inv) % n
                assert 2 <= eta < n
                predicted, remainder = divmod(comb(n, eta-1)*comb(n, eta), n)
                assert remainder == 0 and N == predicted, (n, F, (r,y), N, eta)
                residual += weight
            if N == 0:
                if bad == 0:
                    print("COUNTEREXAMPLE: n, full fibres, singleton =", n, F, (r,y), flush=True)
                bad += weight
            if minimum is None or N < minimum:
                minimum, minimizers, witness = N, weight, (F, (r,y))
            elif N == minimum:
                minimizers += weight

    assert len(seen) == comb(2*n-1, 3)
    assert tested == comb(2*n, 4)*(2*n-4)*m
    print(n, tested, bad, minimum, minimizers, residual, witness, flush=True)

print("n | distinct sets | N=0 | min N | sets attaining min | h=n sets formula-checked | min witness (full (r,y)'s; singleton (x,y))")
for n in range(4, 33, 2):
    test(n)
```
