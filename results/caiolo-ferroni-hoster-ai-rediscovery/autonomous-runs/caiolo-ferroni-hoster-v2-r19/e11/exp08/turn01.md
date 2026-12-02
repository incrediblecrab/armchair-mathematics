```python
from itertools import combinations, product
from fractions import Fraction
import numpy as np

def geometry(q, d):
    X = np.array(list(product(range(q), repeat=d)), dtype=np.int32)
    weights = q ** np.arange(d - 1, -1, -1, dtype=np.int32)
    levels = []
    for k in range(d):
        tables, bases, reps = [], [], []
        for piv in combinations(range(d), k):
            free = tuple(j for j in range(d) if j not in piv)
            digits = q ** np.arange(len(free) - 1, -1, -1, dtype=np.int32)
            rep = np.flatnonzero((X[:, piv] == 0).all(axis=1))
            slots = [(i, j) for i in range(k) for j in free if j > piv[i]]
            for entries in product(range(q), repeat=len(slots)):
                V = np.zeros((k, d), dtype=np.int32)
                for i, j in enumerate(piv):
                    V[i, j] = 1
                for ij, v in zip(slots, entries):
                    V[ij] = v
                residues = (X[:, free] - X[:, piv] @ V[:, free]) % q
                table = (residues @ digits).astype(np.int16)
                assert np.array_equal(table[rep], np.arange(len(rep)))
                tables.append(table)
                bases.append(V @ weights)
                reps.append(rep)
        levels.append((np.stack(tables), bases, reps))
    return X, levels

def selected(X, owners, size):
    return X[np.arange(len(X)), 1 + np.asarray(owners)[X[:, 0]]] < size

def Q(j, x):
    return (-1)**j * sum(x**i for i in range(j + 1))

def fiber(owners):
    q = 5
    X, levels = geometry(q, 3)
    keep = selected(X, owners, 2)
    seen, flats = {frozenset()}, []
    for k, (tables, _, _) in enumerate(levels):
        for table in tables:
            for c in range(q**(3-k)):
                F = frozenset(np.flatnonzero(keep & (table == c)))
                # First occurrence has the dimension of the affine span.
                if F not in seen:
                    seen.add(F)
                    flats.append((k, F))
    E = frozenset(np.flatnonzero(keep))
    assert E not in seen
    flats.append((3, E))
    supers = [[j for j, (l, G) in enumerate(flats) if k < l and F < G]
              for k, F in flats]
    def evaluate(x):
        G, C = [0]*len(flats), [0]*len(flats)
        for i in reversed(range(len(flats))):
            k = flats[i][0]
            C[i] = (-x)**(3-k)
            G[i] = (-x)**(4-k)
            for j in supers[i]:
                t = flats[j][0] - k
                C[i] -= Q(t, x)*C[j]
                G[i] -= q**t*Q(t, x)*G[j] + Q(t+1, x)*C[j]
            G[i] -= Q(1, x)*C[i]
        return (-x)**5 - sum(q**(k+1)*Q(k+1, x)*G[i] + Q(k+2, x)*C[i]
                             for i, (k, _) in enumerate(flats))
    A, C, h1, h2 = map(evaluate, (0, -1, 1, 2))
    B, rem = divmod(h1 - 16*A - C, 4)
    assert rem == 0 and h2 == 81*A + 18*B + 4*C
    return A, B, C

def direct(q, X, levels, owners, size):
    flags = [1] + [0]*15
    lower = []
    for k, (tables, _, _) in enumerate(levels):
        F = np.zeros((len(tables), q**(4-k), 1 << k), dtype=np.int64)
        if k == 0:
            F[0, :, 0] = selected(X, owners, size)
        else:
            for j in range(k):
                _, bases, reps = levels[j]
                for i, (basis, rep) in enumerate(zip(bases, reps)):
                    ids = np.flatnonzero((tables[:, basis] == 0).all(axis=1))
                    dest = tables[np.ix_(ids, rep)]
                    for m in range(1 << j):
                        np.add.at(F[:, :, (1 << j) | m],
                                  (ids[:, None], dest), lower[j][i, :, m])
            # A k-space is spanned iff it contains two distinct spanned
            # (k-1)-spaces. The corresponding singleton flag counts these.
            spanned = F[:, :, 1 << (k-1)] >= 2
            F *= spanned[:, :, None]
            F[:, :, 0] = spanned
        lower.append(F)
        flags[1 << k:1 << (k+1)] = list(map(int, F.sum(axis=(0, 1))))
    assert flags[8] >= 2
    beta = flags.copy()
    for b in (1, 2, 4, 8):
        for m in range(16):
            if m & b:
                beta[m] -= beta[m ^ b]
    A, B, C = beta[15], beta[14] + beta[13] + beta[11], beta[10]

    # Independently evaluate Q^{-1}R on the counted flags.
    for x in (0, -1, 1, 2):
        total = 0
        for m, n in enumerate(flags):
            last, w = 0, n
            for r in range(1, 5):
                if m & (1 << (r-1)):
                    w *= -Q(r-last, x)
                    last = r
            gap = 5-last
            total += w*((-x)**gap - Q(gap, x))
        assert total == A*(1+x)**4 + B*x*(1+x)**2 + C*x*x
    return (A, B, C), flags

for q, size, cases in (
    (5, 2, [("aligned", (0,)*5), ("switch 2,3", (0,)*2 + (1,)*3)]),
    (7, 3, [("switch 5,1,1", (0,)*5 + (1,2)),
            ("switch 3,2,2", (0,)*3 + (1,)*2 + (2,)*2)])
):
    X, levels = geometry(q, 4)
    for name, owners in cases:
        abc, flags = direct(q, X, levels, owners, size)
        if q == 5:
            assert fiber(owners) == abc
        A, B, C = abc
        assert flags[1] == size*q**3
        J = Fraction(4*A*C, B*B)
        print(q, name, "flag counts in bitmask order:", flags)
        print("ABC", abc, "B^2-4AC", B*B-4*A*C, "B^2-8AC", B*B-8*A*C,
              "4AC/B^2", J, float(J), flush=True)
```
