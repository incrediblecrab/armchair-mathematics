```python
from fractions import Fraction
from itertools import combinations
import numpy as np

def fwht(v):
    a = v.copy()
    h = 1
    while h < len(a):
        u = a.reshape(-1, 2*h)
        l, r = u[:, :h].copy(), u[:, h:].copy()
        u[:, :h], u[:, h:] = l + r, l - r
        h *= 2
    return a

for n in (5, 6):
    edges = list(combinations(range(n), 2))  # star at vertex zero comes first
    m, tree = len(edges), n-1
    N = 1 << m
    star = [sum(1 << e for e, uv in enumerate(edges) if i in uv) for i in range(n)]
    cuts = [0]
    for s in star[1:]:
        cuts += [c ^ s for c in cuts]
    reps = np.arange(0, N, 1 << tree, dtype=np.int64)
    cosets = reps[:, None] ^ np.array(cuts)[None, :]
    assert np.array_equal(np.sort(cosets.ravel()), np.arange(N))
    even = np.array([t for t in range(1, N)
                     if all((t & s).bit_count() % 2 == 0 for s in star)])
    assert len(even) == len(reps)-1
    z = np.arange(N, dtype=np.int64)
    signs = 1 - 2*((z[:, None] >> np.arange(m)) & 1)

    for label, w in [('equal', np.ones(m, dtype=np.int64)),
                     ('lex 1..m', np.arange(1, m+1, dtype=np.int64))]:
        f = signs @ w >= 0
        B = sum((f != f[z ^ s]).astype(np.int64) for s in star)
        H = fwht(B)
        assert np.array_equal(fwht(H), N*B)
        base = int(H[0])
        survivors = np.zeros_like(H)
        survivors[0], survivors[even] = H[0], H[even]
        numer = B[cosets].sum(axis=1) * (N//len(cuts))
        assert np.array_equal(fwht(survivors)[reps], numer)
        delta = numer - base
        l1 = int(np.abs(H[even]).sum())
        energy = int(H[even] @ H[even])
        assert sum(int(x)**2 for x in delta) == len(reps)*energy
        def frac(x):
            return Fraction(int(x), N)
        print(f"K{n} {label}: cosets={len(reps)}, nonzero dependency coefficients="
              f"{np.count_nonzero(H[even])}/{len(even)}")
        print(f"  E[B]={frac(base)}, I(all+)={frac(numer[0])}, "
              f"min correction={frac(delta.min())}, max correction={frac(delta.max())}, "
              f"sum abs={frac(l1)}, max I={frac(numer.max())}")
        print(f"  first maximizing negative-edge mask={int(reps[delta.argmax()]):#x}, "
              f"mean square correction={Fraction(energy, N*N)}, "
              f"positive max / sum abs={Fraction(int(delta.max()), l1) if l1 else 'n/a'}")
```
