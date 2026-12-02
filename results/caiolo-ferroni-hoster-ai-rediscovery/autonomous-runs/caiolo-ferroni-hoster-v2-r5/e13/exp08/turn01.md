```python
from itertools import product
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix, vstack

def census(q):
    directions = [(1, a) for a in range(q)] + [(0, 1)]
    points = []
    for plane in range(7):
        for a, b in directions:
            v = ((a,b,0,0,0,0), (0,0,a,b,0,0), (0,0,0,0,a,b),
                 (a,b,-a,-b,0,0), (0,0,a,b,-a,-b),
                 (-a-b,-b,0,0,a,b), (-a,-a-b,0,0,a,b))[plane]
            points.append(tuple(c % q for c in v))

    def normalize(v):
        inv = pow(next(c for c in v if c), -1, q)
        return tuple(c * inv % q for c in v)

    assert len(set(map(normalize, points))) == 7 * (q+1)
    nfixed = 5 * (q+1)
    nm = 1 << (2 * (q+1))
    full = (1 << len(points)) - 1

    # Every ambient subspace is an intersection of hyperplanes.
    traces = set()
    for v in product(range(q), repeat=6):
        if next((c for c in v if c), 0) == 1:
            traces.add(sum(1 << j for j, p in enumerate(points)
                           if sum(a*b for a, b in zip(v, p)) % q == 0))
    flats = {full}
    for t in traces:
        flats.update({f & t for f in flats})

    def rank(mask):
        basis = {}
        while mask:
            bit = mask & -mask
            mask ^= bit
            v = points[bit.bit_length()-1]
            for i in range(6):
                a = v[i]
                if not a:
                    continue
                if i not in basis:
                    basis[i] = normalize(v)
                    break
                v = tuple((x-a*y) % q for x, y in zip(v, basis[i]))
        return len(basis)

    groups = [[] for _ in range(7)]
    for f in flats:
        groups[rank(f)].append(f)
    groups = [np.array(sorted(g), dtype=np.int64) for g in groups]
    assert groups[0].tolist() == [0] and groups[6].tolist() == [full]
    ordered = np.concatenate(groups)

    # Among full flats with identical retained trace, the unique least one
    # is the full closure of that trace. Its rank and inclusion order are
    # therefore the correct ones for the restricted lattice.
    active = np.zeros((len(ordered), nm), dtype=bool)
    for m in range(nm):
        keep = (1 << nfixed) - 1 | (m << nfixed)
        _, first = np.unique(ordered & keep, return_index=True)
        active[first, m] = True
    alive = np.split(active, np.cumsum([len(g) for g in groups])[:-1])
    assert alive[0].all() and alive[6].all()

    inc, row_bound = {}, {}
    for i, a in enumerate(groups):
        for j in range(i+1, 7):
            b = groups[j]
            blocks = []
            for start in range(0, len(a), 128):
                s = a[start:start+128, None]
                blocks.append(csr_matrix((s & b) == s, dtype=np.int64))
            mat = inc[i,j] = vstack(blocks, format="csr")
            row_bound[i,j] = int(np.diff(mat.indptr).max())

    # Solve B H = Z on the top column: B_d=(-1)^d(1+...+x^d),
    # Z_d=(-x)^d (Props. 4.6-4.7). Keep every coefficient.
    gamma = []
    for start in range(0, nm, 32):
        stop = min(start+32, nm)
        width = stop-start
        H = {}
        for i in range(6, -1, -1):
            d = 6-i
            h = np.zeros((len(groups[i]), width, d+1), dtype=np.int64)
            h[:, :, d] = (-1)**d
            for j in range(i+1, 7):
                gap = j-i
                upper = H[j]
                length = upper.shape[2]
                bound = row_bound[i,j] * int(np.abs(upper).max())
                assert int(np.abs(h).max()) + (gap+1)*bound < 2**63
                sums = (inc[i,j] @ upper.reshape(len(groups[j]), -1)
                        ).reshape(len(groups[i]), width, length)
                for k in range(gap+1):
                    if gap % 2:
                        h[:, :, k:k+length] += sums
                    else:
                        h[:, :, k:k+length] -= sums
            h *= alive[i][:, start:stop, None]
            if d:
                assert not h[:, :, d].any()
                assert np.array_equal(h[:, :, :d], h[:, :, :d][:, :, ::-1])
            H[i] = h
        for row in H[0][0]:
            h0, h1, h2 = map(int, row[:3])
            gamma.append((h0, h1-5*h0, h2-3*h1+5*h0))

    # Independent flag-h check (Thm. 4.9) on both endpoints, the
    # closest collision, and any nonpositive discriminant.
    def flag_gamma(m):
        paths = {0: (6, np.ones(1, dtype=np.int64))}
        beta = [1]
        for s in range(1, 32):
            bit = s & -s
            i = bit.bit_length()
            j, suffix = paths[s ^ bit]
            counts = (inc[i,j] @ suffix) * alive[i][:, m]
            paths[s] = (i, counts)
            beta.append(int(counts.sum()))
        for i in range(5):
            for s in range(32):
                if s & (1 << i):
                    beta[s] -= beta[s ^ (1 << i)]
        return tuple(sum(beta[31 ^ s] for s in range(16)
                         if not (s & (s << 1)) and s.bit_count() == k)
                     for k in range(3))

    assert len(gamma) == nm and all(min(g) > 0 for g in gamma)
    D = [b*b-4*a*c for a,b,c in gamma]
    R = [Fraction(4*a*c, b*b) for a,b,c in gamma]
    close = max(range(nm), key=R.__getitem__)
    for m in {0, nm-1, close} | {m for m in range(nm) if D[m] <= 0}:
        assert flag_gamma(m) == gamma[m]

    print("q =", q, "masks =", nm, "distinct gamma triples =", len(set(gamma)))
    print("full flat counts by rank:", [len(g) for g in groups])
    print("D negative/zero/positive:", sum(d < 0 for d in D),
          D.count(0), sum(d > 0 for d in D))
    print("componentwise minima of A,B,C:", tuple(map(min, zip(*gamma))))
    for label, m in [("none retained", 0), ("all retained", nm-1),
                     ("min D", D.index(min(D))), ("max collision ratio", close)]:
        print(label, "retained mask =", hex(m), "gamma =", gamma[m],
              "D =", D[m], "4AC/B^2 =", str(R[m]))
    print("common cuts (k, max k^2 G(-1/k)):",
          [(k, v) for k in range(1, 21)
           if (v := max(k*k*a-k*b+c for a,b,c in gamma)) < 0])
    print("max collision ratio by retained count:",
          [str(max(R[m] for m in range(nm) if m.bit_count() == k))
           for k in range(2*(q+1)+1)])
    for m, d in enumerate(D):
        if d <= 0:
            print("nonpositive discriminant:", q, hex(m), gamma[m], d)
    print(flush=True)

# Low bits retain T-plane points; high bits retain L-plane points.
# Each block uses u=(1,0),(1,1),...,(1,q-1),(0,1), in that order.
for q in (2, 3):
    census(q)
```
