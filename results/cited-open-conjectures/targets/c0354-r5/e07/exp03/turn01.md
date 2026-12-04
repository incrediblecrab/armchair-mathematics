```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb
import numpy as np

D = range(32)
rank = [s.bit_count() for s in D]
meet = np.array([[(s & t).bit_count() for t in D] for s in D])
hs = [0, 1]
for d in range(5):
    hs = [a | (b << (1 << d)) for a in hs for b in hs if not (a & ~b)]
assert len(hs) == 7581

tables = set()
for h in hs:
    b = tuple((h >> s) & 1 for s in D)
    pos = [s for s in D if b[s]]
    if all((s & t).bit_count() >= 2 for s in pos for t in pos):
        tables.add(tuple(b[s] - b[31 ^ s] for s in D))
    if all(b[s] + b[31 ^ s] == 1 for s in D):
        tables.add(tuple(rank[s] - 2 - b[s] for s in D))
tables = sorted(tables)
A = np.array(tables, dtype=np.int16)
assert np.all(A == -A[:, ::-1])
assert np.all(A[:, :, None] + A[:, None, :] <= meet)
support = {}
for f in tables:
    bits = 0
    for k in range(5):
        inc = {f[s | (1 << k)] - f[s] for s in D if not s & (1 << k)}
        assert inc <= {0, 1}
        bits |= (1 in inc) << k
    support[f] = bits

# A simultaneous permutation changes neither score nor support overlap.
# Enumerate one f per orbit against EVERY labeled g, with orbit multiplicity.
perms = [[sum(1 << p[k] for k in range(5) if s & (1 << k)) for s in D]
         for p in permutations(range(5))]
unseen = set(tables)
db = {}
orbits = 0
base = 25 * np.arange(len(tables), dtype=np.int64)[:, None]
while unseen:
    f = min(unseen)
    orb = {tuple(f[s] for s in perm) for perm in perms}
    assert orb <= unseen
    unseen -= orb
    orbits += 1
    codes = base + 5 * (np.array(f) + 2) + (A[:, ::-1] + 2)
    H = np.bincount(codes.ravel(), minlength=25*len(tables)).reshape(-1, 25)
    for g, row in zip(tables, H.astype(np.uint8)):
        key = (row.tobytes(), bool(support[f] & support[g]))
        if key not in db:
            db[key] = [0, f, g]
        db[key][0] += len(orb)

keys = list(db)
H = np.array([np.frombuffer(key[0], dtype=np.uint8) for key in keys], dtype=np.int64)
overlap = np.array([key[1] for key in keys])
mult = np.array([db[key][0] for key in keys], dtype=np.int64)
assert int(mult.sum()) == len(tables)**2 and np.all(H.sum(axis=1) == 32)
print("Tables by f(empty):", sorted(Counter(f[0] for f in tables).items()),
      "orbits:", orbits, "ordered labeled pairs:", int(mult.sum()),
      "distinct histograms:", len({k[0] for k in keys}))

def L(a, r):
    return sum(comb(a, k) for k in range(min(r, a) + 1))

def certificate(idx, p, q, i, j):
    _, f, g = db[keys[idx]]
    x, y = p + 2*i, q + 2*j
    omit = [i + f[s] for s in D]
    take = [j + g[31 ^ s] for s in D]
    assert all(0 <= u <= x for u in omit) and all(0 <= v <= y for v in take)
    min_int = min(max(0, x-omit[s]-omit[t]) + (s&t).bit_count() for s in D for t in D)
    min_om = min(max(0, y-take[s]-take[t]) + (31^(s|t)).bit_count() for s in D for t in D)
    terms = [L(x, omit[s])*L(y, take[s]) for s in D]
    assert min_int >= p and min_om >= q
    return dict(pqij=(p,q,i,j), f=f, g=g, terms=terms, size=sum(terms),
                min_intersection=min_int, min_common_omission=min_om)

status, by_ij = Counter(), Counter()
nearest = None
first_win = True
for p in range(2, 9):
    for q in range(p, 9):
        for i in (2, 3, 4):
            for j in (2, 3, 4):
                h = i+j+2
                P = [2*L(p+2*k,k)*L(q+2*(h-k),h-k) for k in range(h+1)]
                M, reachable = max(P), max(P[i:i+3])
                x, y = p+2*i, q+2*j
                weights = [L(x,i+a)*L(y,j+b) for a in range(-2,3) for b in range(-2,3)]
                scores = H @ np.array(weights, dtype=np.int64)
                top, shared = int(scores.max()), int(scores[overlap].max())
                assert top >= reachable
                status["tested"] += 1
                status["above_full_product"] += top > M
                status["equal_full_product"] += top == M
                status["above_reachable_product"] += top > reachable
                status["overlap_at_reachable_or_better"] += shared >= reachable
                by_ij[i,j] += top == M
                record = (Fraction(M-shared, M), p,q,i,j, M,shared,reachable)
                if nearest is None or record < nearest:
                    nearest = record
                if (p,q,i,j) == (2,2,2,3):
                    assert M == 71796
                    print("Initial: products by split =", P, "table maximum =", top,
                          "labeled maximizers =", int(mult[scores == top].sum()),
                          "next distinct score =", int(scores[scores < top].max()),
                          "best with overlapping supports =", shared,
                          "overlapping maximizers at overall maximum =",
                          int(mult[overlap & (scores == top)].sum()))
                    k = int(np.flatnonzero(overlap & (scores == shared))[0])
                    print("Initial best overlapping example:", certificate(k,p,q,i,j))
                if top > M and first_win:
                    k = int(np.argmax(scores))
                    cert = certificate(k,p,q,i,j)
                    assert cert["size"] == top
                    print("STRICT COUNTEREXAMPLE:", cert, "all split products:", P)
                    first_win = False

print("Grid counts:", dict(status))
print("Full-product ties out of 28 per (i,j):", sorted(by_ij.items()))
print("Closest overlapping score by relative full-product deficit "
      "(fraction,p,q,i,j,M,score,reachable):", nearest)
```
