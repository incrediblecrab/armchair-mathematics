```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import lcm
import numpy as np

# F4 = F2[w]/(w^2+w+1), encoded as 0, 1, w, w+1; addition is XOR.
M = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)

def mm(a, b):
    return np.bitwise_xor.reduce(M[a[:, :, None], b[None, :, :]], axis=1)

def experiment(n, expected_frames, absent_prime):
    radix = 4**np.arange(n, dtype=np.int64)
    V = ((np.arange(4**n)[:, None] // radix) % 4).astype(np.uint8)
    lead = V[np.arange(len(V)), (V != 0).argmax(axis=1)]
    L = V[(lead == 1) & (np.count_nonzero(V, axis=1) % 2 == 1)]
    H = mm(bar[L], L.T)
    later = [sum(1 << int(j) for j in np.flatnonzero(H[i] == 0) if j > i)
             for i in range(len(L))]

    def frames(prefix, allowed):
        if len(prefix) == n:
            yield prefix
            return
        while allowed:
            bit = allowed & -allowed
            allowed ^= bit
            i = bit.bit_length() - 1
            yield from frames(prefix + (i,), allowed & later[i])

    F = np.array(list(frames((), (1 << len(L)) - 1)), dtype=np.int16)
    print("n, nonsingular lines, unordered frames:", n, len(L), len(F), flush=True)
    assert len(F) == expected_frames

    P = np.array(list(permutations(range(n))))
    O = np.ascontiguousarray(F[:, P].reshape(-1, n).T)
    phases = np.array(list(product((1,2,3), repeat=n-1)), dtype=np.uint8)
    N = len(F) * len(P) * len(phases)
    normdiag = np.column_stack((np.ones(len(phases), dtype=np.uint8), phases))
    prodphase = np.ones(len(phases), dtype=np.uint8)
    for col in phases.T:
        prodphase = M[prodphase, col]
    scales = {d: np.column_stack((phases, bar[M[d, prodphase]])) for d in (1,2,3)}

    # Determinants of the normalized frame bases; permutation signs are 1.
    bases = L[F]
    det = np.zeros(len(F), dtype=np.uint8)
    for p in P:
        t = np.ones(len(F), dtype=np.uint8)
        for i, j in enumerate(p):
            t = M[t, bases[:, i, j]]
        det ^= t
    assert np.all(det != 0)
    line_index = np.full(len(V), -1, dtype=np.int16)
    for s in (1,2,3):
        line_index[M[s, L] @ radix] = np.arange(len(L))

    weights = 4**np.arange(n*n-1, -1, -1, dtype=np.int64)
    buckets = defaultdict(list)
    classes = []
    covered = 0

    def inspect(A):
        nonlocal covered
        tr = int(np.bitwise_xor.reduce(A.diagonal()))
        # All D^{-1} A D. Fixing D[0,0]=1 removes the common scalar.
        variants = M[M[bar[normdiag][:, :, None], A], normdiag[:, None, :]]
        labels = np.unique(variants.reshape(-1, n*n) @ weights)
        for keys in buckets[tr]:
            if np.any(keys[np.searchsorted(keys, labels)] == labels):
                return

        images = mm(L, A.T)
        perm = line_index[images @ radix]
        assert np.array_equal(np.sort(perm), np.arange(len(L)))
        fixed = int(np.count_nonzero(np.all(np.sort(perm[F], axis=1) == F, axis=1)))

        # K[i,j] = <L_i,A L_j>. Restricting K to an ordered orthonormal
        # frame gives the matrix of A in that basis, without any phase choices.
        K = mm(bar[L], images.T)
        codes = np.zeros(O.shape[1], dtype=np.int64)
        for oi in O:
            for oj in O:
                codes <<= 2
                codes |= K[oi, oj]
        keys, counts = np.unique(codes, return_counts=True)
        keys = np.append(keys, np.int64(4**(n*n)))
        pos = np.searchsorted(keys, labels)
        matches = int(counts[pos[keys[pos] == labels]].sum())

        # Each ordered frame has 3^(n-1) determinant-one lifts. They
        # distribute equally over its distinct diagonal conjugates since
        # gcd(n,3)=1: every common-scalar orbit has one determinant-one lift.
        assert len(phases) % len(labels) == 0
        centralizer = matches * (len(phases) // len(labels))
        assert centralizer and N % centralizer == 0
        size = N // centralizer
        unseen = set(range(len(L)))
        order = 1
        while unseen:
            i = next(iter(unseen))
            k = 0
            while i in unseen:
                unseen.remove(i)
                i = int(perm[i])
                k += 1
            order = lcm(order, k)
        buckets[tr].append(keys)
        classes.append((order, size, fixed))
        covered += size
        assert covered <= N

    I = np.eye(n, dtype=np.uint8)
    for p in P:
        for s in scales[1]:
            inspect(M[I[:, p], s])

    # Sampling only proposes representatives. The exact class equation,
    # not a sampling estimate, is the stopping and completeness criterion.
    rng = np.random.default_rng(20261202 + n)
    for _ in range(50000):
        if covered == N:
            break
        f = rng.integers(len(F))
        p = P[rng.integers(len(P))]
        s = scales[int(det[f])][rng.integers(len(phases))]
        inspect(M[bases[f, p].T, s])

    assert covered == N
    assert sum(size * fixed for _, size, fixed in classes) == N
    zeros = [(order, size) for order, size, fixed in classes if fixed == 0]
    D = sum(size for _, size in zeros)
    forced = sum(size for order, size in zeros if order % absent_prime == 0)
    print("classes:", len(classes))
    print("derangement (order, class size): multiplicity", sorted(Counter(zeros).items()))
    print("|G|, D, delta, 325D-89|G|:", N, D, Fraction(D,N), 325*D-89*N)
    print("absent-prime mass, remaining derangement mass:",
          Fraction(forced,N), Fraction(D-forced,N), flush=True)

experiment(4, 40, 5)
experiment(5, 1408, 11)
```
