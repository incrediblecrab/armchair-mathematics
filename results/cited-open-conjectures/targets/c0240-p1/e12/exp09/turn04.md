```python
from itertools import permutations
import numpy as np

# At 63, also allow "same test" to mean either a singleton at any height
# or a strict majority of one of the three vertical triples.
N = 63
U = (1 << N) - 1
L = (0, 1, 3)
crt = {(k % 7, k % 9): k for k in range(N)}

def rot(D, t):
    return ((D << t) & U) | (D >> (N-t))

def private_weight(points):
    w = {U: 1}
    for x in points:
        sites = sum(1 << ((x-y) % N) for y in points)
        v = w.copy()
        for p, count in w.items():
            z = p & sites
            v[z] = v.get(z, 0) + count
        w = v
    assert sum(w.values()) == 1 << 27
    return w[1]

# A majority indicator is xy+xz+yz-2xyz for binary x,y,z.
C = np.zeros((12, 21), dtype=np.int64)
C[:9, :9] = np.eye(9, dtype=np.int64)
for c in range(3):
    C[9+c, 9+4*c:13+4*c] = (1, 1, 1, -2)

def terms(D, i):
    row = [rot(D, crt[i, h]) for h in range(9)]
    result = row.copy()
    for c in range(3):
        x, y, z = row[c::3]
        result.extend((x & y, x & z, y & z, x & y & z))
    return result

def exact_line(D, sign):
    X, Y, Z = (terms(D, (sign*i) % 7) for i in L)
    # Holes witnessing all specified shifts are precisely the subsets
    # of the intersection of those shifted copies of D.
    T = np.fromiter((1 << (xy & z).bit_count()
                     for x in X for y in Y for xy in (x & y,) for z in Z),
                    dtype=np.int64, count=21**3).reshape((21,)*3)
    counts = np.einsum("ip,jq,kr,pqr->ijk", C, C, C, T, optimize=True)
    assert counts.min() >= 0
    return int(counts.max()), tuple(map(int, np.unravel_index(counts.argmax(), counts.shape)))

for F in ((0,1,3), (0,3,6)):
    rows = []
    for a,b in permutations(sorted(set(range(9))-set(F)), 2):
        for d in range(7):
            points = [k for k in range(N) if k % 9 in F or
                      (k % 9 == a and k % 7 in L) or
                      (k % 9 == b and (d-k) % 7 in L)]
            D = sum(1 << x for x in points)
            p = private_weight(points)
            for s in (1,-1):
                M, arg = exact_line(D, s)
                # All seven lines are horizontal translates. Thus 7*M
                # bounds the whole outsider pool for every assignment
                # and every possible star center, without a symmetry assumption
                # on the assignment itself.
                rows.append((p - 7*M, M, p, a, b, d, s, arg))
    worst = min(rows)
    print("full", F, "block/orientations",len(rows),
          "site assignments bounded per orientation",12**7,
          "range of exact per-line maxima",(min(r[1] for r in rows),max(r[1] for r in rows)),
          "strict private domination",sum(r[0]>0 for r in rows),
          "worst (private-7M,M,private,a,b,delta,sign,line choices)",worst,
          flush=True)
```
