```python
from collections import Counter
import numpy as np

def test(n):
    C = 2 * np.eye(n, dtype=np.int32)
    for i, j in [(i, i + 1) for i in range(n - 2)] + [(2, n - 1)]:
        C[i, j] = C[j, i] = -1
    Crows = C.tolist()
    omitted = (1, 3)  # zero-based: nodes 2 and 4
    both = sum(1 << i for i in omitted)
    assert C[omitted] == 0

    def simple_weight(u, i):
        return tuple(v - u[i] * c for v, c in zip(u, Crows[i]))

    # Orbit of omega_2 + omega_4, whose stabilizer is W_J.
    # A shortest left-generator path gives the actual minimal representative a.
    base = tuple(int(i in omitted) for i in range(n))
    weights = [base]
    index = {base: 0}
    regular = [(1,) * n]  # a*rho, which distinguishes actual group elements
    parent, letter, length, support, steps = [-1], [-1], [0], [0], []
    for k, u in enumerate(weights):
        row = []
        for i in range(n):
            v = simple_weight(u, i)
            h = index.get(v)
            if h is None:
                h = index[v] = len(weights)
                weights.append(v)
                regular.append(simple_weight(regular[k], i))
                parent.append(k)
                letter.append(i)
                length.append(length[k] + 1)
                support.append(support[k] | (1 << i))
            row.append(h)
        steps.append(row)

    N = len(weights)
    assert N == {6: 2160, 7: 40320}[n]
    S = np.array(steps, dtype=np.int32).T.copy()
    L = np.array(length, dtype=np.int32)
    U = np.array(regular, dtype=np.int32)
    supp = np.array(support, dtype=np.int32)
    ids = np.arange(N)
    assert all(np.array_equal(p[p], ids) for p in S)

    # Generate every positive root and its reflection permutation on the orbit.
    roots = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    seen = set(roots)
    perms = list(S)
    for k, b in enumerate(roots):
        for i in range(n):
            c = list(b)
            c[i] -= sum(v * h for v, h in zip(b, Crows[i]))
            c = tuple(c)
            if min(c) >= 0 and c not in seen:
                seen.add(c)
                roots.append(c)
                perms.append(S[i, perms[k][S[i]]])
    P = len(roots)
    assert P == {6: 36, 7: 63}[n]
    R = np.array(roots, dtype=np.int32)
    T = np.stack(perms)
    assert all(np.array_equal(p[p], ids) for p in T)

    # w0*a <= w iff both omitted letters occur. Right W_J factors do
    # not change this test, so it counts full degrees even at nonminimal endpoints.
    inside = (supp & both) == both
    degree = inside[T].sum(axis=0)
    top_length = P - 2
    q = degree - top_length
    assert min(q[inside]) == 0 and max(q[inside]) <= 2

    # A quotient reflection endpoint counts as an actual minimal endpoint
    # precisely when its representative and s_beta*a agree on rho.
    actual = np.empty((P, N), dtype=bool)
    for r, b in enumerate(R):
        reflected = U - (U @ b)[:, None] * (b @ C)
        actual[r] = (reflected == U[T[r]]).all(axis=1)
    upward = actual & (L[T] < L[None, :]) & inside[T]
    detectors = (upward & (q[T] > 0)).sum(axis=0)

    seed_roots = np.flatnonzero((R[:, 1] > 0) & (R[:, 3] > 0))
    seeds = T[seed_roots, 0]
    assert len(set(seeds.tolist())) == len(seeds)
    for r, k in zip(seed_roots, seeds):
        assert inside[k] and q[k] == 1
        for i in omitted:
            assert np.flatnonzero((supp[T[:, k]] & (1 << i)) == 0).tolist() == [r]

    # In a=w0*x coordinates the wanted closure goes UP by quotient covers.
    witness = np.full(N, -1, dtype=np.int32)
    witness[seeds] = seed_roots
    for level in range(1, int(max(L)) + 1):
        col = np.flatnonzero((L == level) & (witness < 0))
        if not len(col):
            continue
        dest = T[:, col]
        ok = actual[:, col] & (L[dest] == level - 1) & (witness[dest] >= 0)
        jj = np.flatnonzero(ok.any(axis=0))
        if len(jj):
            witness[col[jj]] = witness[dest[ok[:, jj].argmax(axis=0), jj]]

    def word(k):
        a = []
        while k:
            a.append(letter[k])
            k = parent[k]
        return a

    def digits(k):
        return ''.join(str(i + 1) for i in word(k)) or 'e'

    zero = np.flatnonzero(inside & (q == 0))
    starts = zero[witness[zero] >= 0]
    # Independent Bruhat subword check of the marking, at every zero start.
    for k in zero:
        h = seeds.copy()
        for i in word(k):
            nxt = S[i, h]
            h = np.where(L[nxt] < L[h], nxt, h)
        assert bool((h == 0).any()) == (witness[k] >= 0)

    def histogram(values):
        return dict(sorted(Counter(map(int, values)).items()))

    print(f'E{n}: quotient={N}, reflections={P}, length(w)={top_length}, '
          f'in_interval={int(inside.sum())}, defect_hist={histogram(q[inside])}')
    print('shared-root witnesses=', len(seeds), 'marked=', int((witness >= 0).sum()),
          'marked_zero=', len(starts), 'positive_neighbor_hist=', histogram(detectors[starts]),
          'minimum=', int(detectors[starts].min()) if len(starts) else None, flush=True)
    if not len(starts):
        return
    k = min(starts, key=lambda a: (detectors[a], L[a], digits(a)))
    r = witness[k]
    z = T[r, 0]
    h, embedding = z, []
    for p, i in enumerate(word(k), 1):
        nxt = S[i, h]
        if L[nxt] < L[h]:
            embedding.append(p)
            h = nxt
    assert h == 0
    excluded = lambda a: [roots[j] for j in np.flatnonzero(~inside[T[:, a]])]
    print('minimum example, words after w0: x=', digits(k), 'z=', digits(z),
          'shared root=', roots[r], 'positions of a reduced word for w0*z in w0*x=', embedding)
    print('x: length,degree,excluded=', P - int(L[k]), int(degree[k]), excluded(k))
    print('z: length,degree,excluded=', P - int(L[z]), int(degree[z]), excluded(z))
    print('all eligible y = w0*s_b*(w0*x): (b, word after w0, length, degree)')
    for j in np.flatnonzero(upward[:, k]):
        h = T[j, k]
        print(roots[j], digits(h), P - int(L[h]), int(degree[h]))
    print(flush=True)

for rank in (6, 7):
    test(rank)
```
