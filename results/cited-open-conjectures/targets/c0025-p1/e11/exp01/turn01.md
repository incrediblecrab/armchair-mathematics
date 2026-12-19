```python
import itertools
from collections import Counter
from fractions import Fraction
import numpy as np

q, d = 3, 2
V = np.array(list(itertools.product(range(q), repeat=3)), dtype=np.int16)
P = np.array([v for v in itertools.product(range(q), repeat=7)
              if next((a for a in v if a), 0) == 1], dtype=np.int16)
I = np.eye(3, dtype=np.int16)

def stabilizer(unitary):
    mats = []
    if not unitary:
        for u in V:
            for v in V:
                n = np.cross(u, v)
                for w in V[(V @ n) % q == 1]:
                    A = np.column_stack((u, v, w))
                    dual = np.column_stack((np.cross(v, w), np.cross(w, u), n))
                    M = np.zeros((7, 7), dtype=np.int16)
                    M[0, 0] = 1
                    M[1:4, 1:4], M[4:, 4:] = A, dual
                    mats.append(M)
        # Zorn coordinates, Q = -octonion norm = r^2 + u.v.
        T = np.zeros((7, 7), dtype=np.int16)
        T[0, 0], T[1:4, 4:], T[4:, 1:4] = -1, -I, -I
        B = np.zeros_like(T)
        B[0, 0], B[1:4, 4:], B[4:, 1:4] = 2, I, I
        target = 1
    else:
        # Descent by T composed with Frobenius: r*sqrt(d), u=x+y*sqrt(d),
        # v=-conj(u). The graph involution conjugates u and negates r.
        X, Y = np.repeat(V, len(V), axis=0), np.tile(V, (len(V), 1))
        keep = ((X*X - d*Y*Y).sum(axis=1) % q == 1)
        X, Y = X[keep], Y[keep]
        for x, y in zip(X, Y):
            perp = ((X @ x - d*(Y @ y)) % q == 0) & ((Y @ x - X @ y) % q == 0)
            for z, w in zip(X[perp], Y[perp]):
                c = np.cross(x, z) + d*np.cross(y, w)
                e = -np.cross(x, w) - np.cross(y, z)
                A, D = np.column_stack((x, z, c)), np.column_stack((y, w, e))
                M = np.zeros((7, 7), dtype=np.int16)
                M[0, 0] = 1
                M[1:4, 1:4], M[1:4, 4:] = A, d*D
                M[4:, 1:4], M[4:, 4:] = D, A
                mats.append(M)
        T = np.diag([-1, 1, 1, 1, -1, -1, -1])
        B = np.diag([2*d, -2, -2, -2, 2*d, 2*d, 2*d])
        target = d
    K = np.stack(mats) % q
    H = np.concatenate((K, K @ T % q)).astype(np.int16)
    return H, B.astype(np.int16) % q, target

for unitary in (False, True):
    H, B, target = stabilizer(unitary)
    n = len(H)
    assert n == 2*q**3*(q**2-1)*(q**3 + (1 if unitary else -1))
    # B is the polar matrix of Q. At q=3 each nonzero square is 1.
    lines = P[((P @ B * P).sum(axis=1) - 2*target) % q == 0]
    assert len(lines) == (351 if unitary else 378)
    Bi = np.zeros_like(B)
    for i, j in zip(*np.nonzero(B)):
        Bi[j, i] = pow(int(B[i, j]), -1, q)
    Hi = (Bi @ H.transpose(0, 2, 1) @ B) % q
    assert np.all(H @ Hi % q == np.eye(7, dtype=np.int16))
    keys = [m.tobytes() for m in H.astype(np.uint8)]
    allkeys = set(keys)
    assert len(allkeys) == n
    unseen = dict(zip(keys, range(n)))
    rows = []
    while unseen:
        key = next(iter(unseen))
        h = H[unseen[key]]
        C = ((H @ h % q) @ Hi % q).astype(np.uint8)
        conjugates = {m.tobytes() for m in C}
        assert conjugates <= unseen.keys()
        for k in conjugates:
            del unseen[k]
        image = lines @ h.T % q
        fp = int(np.all(image == lines, axis=1).sum())
        fm = int(np.all((image + lines) % q == 0, axis=1).sum())
        rows.append((len(conjugates), fp, fm))
    hist = Counter()
    for size, fp, fm in rows:
        hist[fp+fm] += size
    assert sum(hist.values()) == n and 0 not in hist
    delta = 1 - sum(Fraction(c, n*f) for f, c in hist.items())
    print("q=3", "SU:2" if unitary else "SL:2", "degree", len(lines), "|H|", n)
    print("H-classes (size, fixed by +1, fixed by -1):", sorted(rows))
    print("fixed lines : stabilizer elements", sorted(hist.items()))
    print("delta", delta, "excess", delta - Fraction(89, 325))
```
