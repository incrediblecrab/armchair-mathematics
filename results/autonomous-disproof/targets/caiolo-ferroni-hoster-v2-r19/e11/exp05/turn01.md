```python
from itertools import combinations, product
from fractions import Fraction
import numpy as np

def experiment(q):
    def tuples(k):
        return np.array(list(product(range(q), repeat=k)), dtype=np.int32).reshape(q**k, k)

    def weights(k):
        return np.array([q**i for i in reversed(range(k))], dtype=np.int32)

    coords = [tuples(k) for k in range(5)]
    points = coords[4]
    a, b, c, d = points.T
    squares = {i*i % q for i in range(1, q)}
    S = sorted(set(range(q)) - {(-t) % q for t in squares})
    cases = [
        ("bent", S, np.isin((d-a*c-b*b) % q, S)),
        ("straight control", S, np.isin(d, S)),
    ]
    if q == 5:
        det = (a*d-b*c) % q
        for levels in (sorted(squares), sorted(squares | {0})):
            cases.append(("determinant", levels, np.isin(det, levels)))
        assert [int(row[2].sum()) for row in cases[-2:]] == [240, 385]
    keep = np.column_stack([row[2] for row in cases])
    m = len(cases)
    assert np.array_equal(keep[(c == 0) & (d == 0), 0], b[(c == 0) & (d == 0)] == 0)

    # A direction is a reduced row-echelon basis. Each point's coset
    # label is its residual on the nonpivots after eliminating the pivots.
    labels, annihilates, reps, bases = [], [], [], []
    for k in range(5):
        lab, rep, bas = [], [], []
        for piv in combinations(range(4), k):
            free = tuple(j for j in range(4) if j not in piv)
            slots = [(i, j) for i, p in enumerate(piv) for j in free if j > p]
            representatives = coords[4-k] @ weights(4)[list(free)]
            pc, fc = points[:, list(piv)], points[:, list(free)]
            for values in product(range(q), repeat=len(slots)):
                U = np.zeros((k, 4), dtype=np.int32)
                for i, p in enumerate(piv):
                    U[i, p] = 1
                for (i, j), v in zip(slots, values):
                    U[i, j] = v
                residue = (fc - pc @ U[:, list(free)]) % q
                lab.append((residue @ weights(4-k)).astype(np.int16))
                rep.append(representatives)
                bas.append(U @ weights(4))
        labels.append(np.stack(lab))
        annihilates.append(np.ascontiguousarray(labels[-1].T == 0))
        reps.append(rep)
        bases.append(bas)

    def spans(P, target):
        D = (P[1:] - P[0]) % q
        r = 0
        for col in range(4):
            nz = np.flatnonzero(D[r:, col])
            if not len(nz):
                continue
            j = r + nz[0]
            D[[r, j]] = D[[j, r]]
            if r + 1 == target:
                return True
            coeff = D[r+1:, col] * pow(int(D[r, col]), -1, q) % q
            D[r+1:] = (D[r+1:] - coeff[:, None] * D[r]) % q
            r += 1
        return False

    # Last column of Q H* = R, simultaneously at x=0,-1,1.
    xs = (0, -1, 1)
    Q = np.array([[(-1)**j * sum(x**i for i in range(j+1)) for x in xs]
                  for j in range(6)], dtype=np.int64)
    R = np.array([[(-x)**j for x in xs] for j in range(6)], dtype=np.int64)
    H = [None] * 5
    totals = np.zeros((5, m), dtype=np.int64)
    pairs = np.zeros(m, dtype=np.int64)
    for k in reversed(range(5)):
        nc = q**(4-k)
        H[k] = np.zeros((len(labels[k]), nc, m, 3), dtype=np.int64)
        for i, lab in enumerate(labels[k]):
            if k == 0:
                valid = keep
            else:
                ids = np.argsort(lab, kind="stable").reshape(nc, q**k)
                counts = keep[ids].sum(axis=1)
                # A nonspanning trace has at most q^(k-1) points.
                valid = counts > q**(k-1)
                for u, t in zip(*np.nonzero((counts >= k+1) & ~valid)):
                    trace = ids[u, keep[ids[u], t]]
                    valid[u, t] = spans(points[trace], k)
                if k == 1:
                    pairs += (counts * (counts-1) // 2).sum(axis=0)
            totals[k] += valid.sum(axis=0)
            val = np.broadcast_to(R[4-k], (nc, m, 3)).copy()
            for e in range(k+1, 5):
                if k:
                    dirs = np.flatnonzero(annihilates[e][bases[k][i]].all(axis=0))
                else:
                    dirs = np.arange(len(labels[e]))
                # One coset of each containing direction passes through
                # any specified representative of the lower affine flat.
                batch = max(1, 32768 // nc)
                for j in range(0, len(dirs), batch):
                    h = dirs[j:j+batch, None]
                    upper_coset = labels[e][h, reps[k][i]]
                    val -= Q[e-k] * H[e][h, upper_coset].sum(axis=0)
            H[k][i] = val * valid[:, :, None]

    n = totals[0]
    assert np.all(totals[4] == 1) and np.array_equal(pairs, n*(n-1)//2)
    bottom = np.broadcast_to(R[5], (m, 3)).copy()
    for k in range(5):
        bottom -= Q[k+1] * H[k].sum(axis=(0, 1))
    for t, (name, levels, _) in enumerate(cases):
        A, C, h1 = map(int, bottom[t])
        B, rem = divmod(h1 - 16*A - C, 4)
        assert rem == 0 and min(A, B, C) > 0
        print("q =", q, name, "levels =", levels,
              "flats by affine dimension =", totals[:, t].tolist(),
              "missing planes =", len(labels[2])*q*q-int(totals[2, t]),
              "H*(0,-1,1) =", (A, C, h1), "gamma =", (A, B, C),
              "B^2-4AC =", B*B-4*A*C, "B^2-8AC =", B*B-8*A*C,
              "4AC/B^2 =", Fraction(4*A*C, B*B), flush=True)

for q in (3, 5, 7):
    experiment(q)
```
