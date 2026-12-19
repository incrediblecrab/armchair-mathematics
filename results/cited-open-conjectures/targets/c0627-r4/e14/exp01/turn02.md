```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

P = 3 ** np.arange(4)
V = (np.arange(81)[:, None] // P) % 3
add = ((V[:, None] + V) % 3) @ P
neg = (-V % 3) @ P
third = neg[add]

def cap(S):
    S = set(S)
    return all(third[x, y] not in S for x, y in combinations(S, 2))

def canonical(D, U):
    # For an ordered affine configuration the row space of the difference
    # matrix is a complete invariant. Minimize over color-preserving orders.
    best = None
    for d in permutations(D):
        for u in permutations(U):
            X = V[list(d + u)]
            A = ((X[1:] - X[0]) % 3).T.copy()
            r = 0
            for j in range(A.shape[1]):
                nz = np.flatnonzero(A[r:, j])
                if not len(nz):
                    continue
                i = r + nz[0]
                A[[r, i]] = A[[i, r]]
                A[r] = A[r] * A[r, j] % 3
                v = A[:, j].copy()
                v[r] = 0
                A = (A - v[:, None] * A[r]) % 3
                r += 1
                if r == 4:
                    break
            key = A.astype("uint8").tobytes()
            if best is None or key < best:
                best = key
    return (len(D), len(U), best)

def stabilizer(D, dim):
    # D contains the standard affine frame of its span.
    n = 3 ** dim
    out = []
    for frame in permutations(D, dim + 1):
        v = V[list(frame)]
        lo = (v[0] + V[:n, :dim] @ (v[1:] - v[0])) % 3
        idx = lo @ P
        if len(set(idx)) != n or set(idx[list(D)]) != set(D):
            continue
        if dim == 4:
            out.append(idx)
        else:
            assert dim == 3
            for direction in V[n:]:
                out.append(((lo[np.arange(81) % n] + V[:, 3:4] * direction) % 3) @ P)
    return np.asarray(out)

def layers(D, U):
    S = np.zeros((13, 81), dtype=bool)
    S[0, 0] = True
    for x in D + D + U:
        S[1:] |= S[:-1, add[neg[x]]]
    assert not S[3, 0]
    H = []
    for j in range(13):
        F = S[12 - j].copy()
        if j <= 3:
            F |= S[3 - j]
        H.append(~F)
    return H

def four_sixes(H):
    if not H[0][0] or any(not H[j].any() for j in (2, 4, 6, 8)):
        return None
    M = {j: [int.from_bytes(row.tobytes(), "little")
             for row in np.packbits(H[j][add], axis=1, bitorder="little")]
         for j in (2, 4, 6, 8)}
    a = M[2][0]
    while a:
        i = (a & -a).bit_length() - 1
        b = a & M[4][i]
        a &= a - 1
        while b:
            j = (b & -b).bit_length() - 1
            ij = add[i, j]
            c = b & M[4][j] & M[6][ij]
            b &= b - 1
            while c:
                k = (c & -c).bit_length() - 1
                w = c & M[4][k] & M[6][add[i, k]] & M[6][add[j, k]] & M[8][add[ij, k]]
                if w:
                    return (i, j, k, (w & -w).bit_length() - 1)
                c &= c - 1
    return None

def paired_core(D, U, H):
    X = V[list(D + U)]
    for c in product(range(3), repeat=len(X)):
        if not any(c) or sum(c) % 3 or np.any((c @ X) % 3):
            continue
        j = sum(c) // 3
        s = np.array(c) != 0
        ell = int(s.sum()) - j
        v = X[s].sum(axis=0) % 3 @ P
        if not np.any(H[j] & H[ell][neg[add[v]]]):
            return c, j, ell, int(v)
    return None

# First locate the two four-six survivors from the supplied exact census,
# starting with the profiles having at least five doubled tokens.
bases = {}
for dim in (3, 4):
    frame = (0,) + tuple(map(int, P[:dim]))
    for rest in combinations(sorted(set(range(3**dim)) - set(frame)), 5 - len(frame)):
        D = frame + rest
        if cap(D):
            bases.setdefault(canonical(D, ()), (D, dim))

print("five-point base types:", list(bases.values()), flush=True)
found = {}
checked = Counter()
for D, dim in bases.values():
    G = stabilizer(D, dim)
    allowed = [x for x in range(81) if x not in D and cap(D + (x,))]
    for m in (1, 2):
        pending = {t for t in combinations(allowed, m) if cap(D + t)}
        while pending:
            t = min(pending)
            images = np.sort(G[:, list(t)], axis=1)
            pending.difference_update(map(tuple, images.tolist()))
            A, B = (D + t, ()) if m == 1 else (D, t)
            H = layers(A, B)
            checked[len(A)] += 1
            y = four_sixes(H)
            if y is None:
                continue
            assert all(H[2 * len(I)][V[[y[i] for i in I]].sum(axis=0).__mod__(3) @ P]
                       for n in range(1, 5) for I in combinations(range(4), n))
            key = canonical(A, B)
            if key not in found:
                found[key] = (A, B)
                print("survivor: doubles", A, "singles", B, "four y", y,
                      "hole sizes j=0..12", [int(h.sum()) for h in H],
                      "paired obstruction on token support", paired_core(A, B, H), flush=True)
print("stabilizer representatives checked by number doubled (sixth double distinguished):",
      dict(checked), "distinct surviving weighted affine orbits:", len(found))
```
