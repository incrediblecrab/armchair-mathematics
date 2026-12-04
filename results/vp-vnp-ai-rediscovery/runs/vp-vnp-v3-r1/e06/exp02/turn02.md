```python
from collections import Counter
from itertools import permutations
from math import comb, factorial

def cycles(n):
    for p in permutations(range(1, n)):
        v = (0,) + p
        yield tuple(zip(v, v[1:] + v[:1]))

# In [t^j] H(A+t*u*w), a monomial records the uncut A-edges,
# the tails carrying u, and the heads carrying w, but not their matching.
for n in range(1, 7):
    layers = [Counter() for _ in range(n+1)]
    for cycle in cycles(n):
        for mask in range(1 << n):
            kept = tuple(sorted(e for h,e in enumerate(cycle) if not (mask >> h & 1)))
            cut = [e for h,e in enumerate(cycle) if mask >> h & 1]
            key = kept, tuple(sorted(i for i,j in cut)), tuple(sorted(j for i,j in cut))
            layers[len(cut)][key] += 1
    for j,L in enumerate(layers):
        mult = factorial(max(0, j-1))
        assert set(L.values()) == {mult}
        assert len(L)*mult == factorial(n-1)*comb(n,j)
    print(f"{n} old vertices: surviving rank-one powers mod 2 =",
          [j for j,L in enumerate(layers) if any(v % 2 for v in L.values())])

# Parallel insertion gadget: two consecutive old edges for each tag i.
# On vertices L_i,M_i,L_next the rank-one term fills the rectangle
# {L_i,M_i} x {M_i,L_next}. Only its two consecutive edges lie on a
# Hamiltonian cycle: M_i cannot use its loop. Retain the edge labels.
for k in range(1, 5):
    n = 2*k
    allowed = set()
    ring = []
    for i in range(k):
        L, M, N = 2*i, 2*i+1, (2*i+2)%n
        allowed.update((p,q) for p in (L,M) for q in (M,N))
        ring.extend([(L,M),(M,N)])
    found = [c for c in cycles(n) if set(c) <= allowed]
    assert len(found) == 1 and set(found[0]) == set(ring)
    # H after the substitutions is prod_i (x_i+t_i)(y_i+t_i).
    # Its all-tags coefficient has x/y coefficient matrix J:
    # entry (S,T) = 1 exactly when T is the complement of S.
    B = 1 << k
    rows = [1 << (B-1-S) for S in range(B)]
    assert len(set(rows)) == B and all(not ((r >> S) & 1) for S,r in enumerate(rows))
    print(f"{k} tags: unique old cycle; target matrix is alternating of rank {B}")
```
