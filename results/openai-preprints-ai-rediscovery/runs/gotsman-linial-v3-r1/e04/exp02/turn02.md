```python
from itertools import permutations, combinations, product
from fractions import Fraction
from math import gcd
import numpy as np

# Prescribing zeros on a union of parity slices leaves one affine subspace.
# Translate it to H = U^perp. Walsh coefficients of a function supported on H
# are constant on each coset of U; discard a coset if ANY mask exceeds degree 3.
for b in (4, 5, 6):
    N = 1 << b
    weight = int.bit_count
    perms = [[sum(1 << p[i] for i in range(b) if x >> i & 1)
              for x in range(N)] for p in permutations(range(b))]
    left = np.array([x for i in range(b) for x in range(N) if not (x >> i & 1)])
    right = np.array([x ^ (1 << i) for i in range(b) for x in range(N)
                      if not (x >> i & 1)])
    level = {(0,)}
    best = {}
    count = 0
    for rank in range(1, b + 1):
        level = {tuple(sorted((*u, *(v ^ j for j in u))))
                 for u in level for v in range(1, N) if v not in u}
        seen = set()
        for u in sorted(level):
            if u in seen:
                continue
            seen.update(tuple(sorted(p[j] for j in u)) for p in perms)
            H = [x for x in range(N) if all(weight(x & j) % 2 == 0 for j in u)]
            reps, degrees = [], []
            for v in range(N):
                coset = [v ^ j for j in u]
                d = max(map(weight, coset))
                if min(coset) == v and d <= 3:
                    reps.append(v)
                    degrees.append(d)
            if not reps:
                continue
            W = np.zeros((len(reps), N), dtype=np.int16)
            for i, v in enumerate(reps):
                W[i, H] = [1 - 2 * (weight(v & x) % 2) for x in H]
            for t in range(1, min(4, len(reps)) + 1):
                # All primitive integer coefficient vectors of l1 norm <= 4,
                # modulo overall sign, in the retained coset basis.
                pats = [c for c in product(range(-4, 5), repeat=t)
                        if c[0] > 0 and all(c) and sum(map(abs, c)) <= 4
                        and gcd(*c) == 1]
                for J in combinations(range(len(reps)), t):
                    d = max(degrees[j] for j in J)  # exact, by disjoint spectra
                    S = np.sign(np.array(pats, dtype=np.int16) @ W[list(J)])
                    mass = np.count_nonzero(S, axis=1)
                    # A counts undirected edges with cost |sgn3(q(x))-sgn3(q(y))|.
                    # Thus B=A/N, rho=mass/N, and the score below is squared.
                    A = np.abs(S[:, left] - S[:, right]).sum(axis=1)
                    count += len(pats)
                    for a, m, c in zip(A.tolist(), mass.tolist(), pats):
                        score = Fraction(a*a, N*b*d*d*m)
                        key = (rank, d)
                        if key not in best or score > best[key][0]:
                            best[key] = (score, a, m, u, tuple((reps[j], k)
                                                              for j,k in zip(J,c)))
    print("b =", b, "vectors =", count, "max B^2/(b*d^2*rho) by (rank,exact degree):")
    print(" ".join(f"{key}:{best[key][0]}" for key in sorted(best)))
    print("winner (score,A,m,U,terms):", max(best.values(), key=lambda row: row[0]))
```
