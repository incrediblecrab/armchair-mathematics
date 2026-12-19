```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, prod
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

triples = list(combinations_with_replacement(range(5), 3))
U = [tuple(t.count(i) for i in range(5)) for t in triples]
omega = sorted((u for u in U if 3 not in u[1:4]), reverse=True)
assert len(U) == 35 and len(omega) == 32
H = {r: sum(v*w for v, w in zip(omega[r-4], (27, 9, 3, 1)))
     for r in range(4, 36)}

coords = {T: tuple(i for i in range(5) if T & (1 << i)) for T in range(1, 32)}
support = [sum(1 << i for i in range(5) if u[i]) for u in U]
# Bit T indicates that this monomial survives on exact support T.
alive = [sum(1 << T for T in coords if (s & T) == s) for s in support]
all_faces = sum(1 << T for T in coords)

@cache
def projected(T, j, k):
    # Deleting one coordinate identifies the zero-sum lattice with Z^(|T|-1).
    return tuple(U[j][i] - U[k][i] for i in coords[T][:-1])

@lru_cache(maxsize=16384)
def index(q, rows):
    if q == 0:
        return 1
    if len(rows) < q:
        return 0
    D = smith_normal_form(Matrix(rows), domain=ZZ)
    return prod(abs(int(D[i, i])) for i in range(q))  # zero iff rank deficient

def evaluate(n, A):
    first = {}
    pairs = []
    compatible = all_faces
    for j, (s, t, u) in enumerate(triples):
        weight = (A[s] + A[t] + A[u]) % n
        k = first.setdefault(weight, j)
        if k != j:
            pairs.append((j, k))
            compatible &= ~(alive[j] ^ alive[k])
    r = len(pairs)
    assert r == 35 - len(first)
    counts = {}
    for T, I in coords.items():
        bit = 1 << T
        if not (compatible & bit):
            continue
        rows = tuple(projected(T, j, k) for j, k in pairs if alive[j] & bit)
        h = index(len(I)-1, rows)
        if h:
            orbit = n // gcd(n, *(A[i] - A[I[0]] for i in I))
            assert h % orbit == 0, (n, A, T, h, orbit)
        counts[T] = h
    assert 31 in counts
    return r, counts

for n in (24, 30, 36):
    stats = Counter()
    torus_hist = Counter()
    by_r = {}
    examples = {}
    def retain(label, score, record):
        if label not in examples or score > examples[label][0]:
            examples[label] = (score, record)

    for abc in combinations(range(2, n), 3):
        A = (0, 1) + abc
        r, counts = evaluate(n, A)
        stats["tested"] += 1
        if counts[31] == 0:
            stats["positive_on_full_torus"] += 1
            continue
        if 0 in counts.values():
            stats["positive_only_on_boundary"] += 1
            continue
        total = sum(counts.values())
        assert 4 <= r <= 35 and n <= total <= 81, (n, A, r, counts)
        gap = total - H[r]
        boundary = total - counts[31]
        stats["finite"] += 1
        stats["strict_excess"] += int(gap > 0)
        stats["equality"] += int(gap == 0)
        stats["finite_with_boundary"] += int(boundary > 0)
        stats["finite_with_extra_full_torus_orbits"] += int(counts[31] > n)
        torus_hist[counts[31]] += 1
        qty, prev = by_r.get(r, (0, 0))
        by_r[r] = (qty+1, max(prev, total))
        rec = (A, r, omega[r-4], H[r], total,
               [(coords[T], h) for T, h in counts.items()])
        retain("closest_to_or_above_bound", (gap, boundary), rec)
        if boundary:
            retain("most_boundary_points", (boundary, gap), rec)
        if counts[31] > n:
            retain("extra_full_torus_example", (gap, counts[31]), rec)

    assert stats["tested"] == comb(n-2, 3)
    print("n =", n, dict(stats), flush=True)
    print("full-torus index frequencies among finite loci:", sorted(torus_hist.items()))
    print("(r, finite cases, max points, conjectured bound):",
          [(r, *by_r[r], H[r]) for r in sorted(by_r)])
    for label, (_, rec) in examples.items():
        print(label, "(A, r, filtered tuple, H, total, support indices) =", rec)
    print(flush=True)
```
