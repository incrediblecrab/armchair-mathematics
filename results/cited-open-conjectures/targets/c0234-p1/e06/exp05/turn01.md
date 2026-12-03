```python
from itertools import product

def field(mod):
    q = 1 << (mod.bit_length() - 1)
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= mod
        return z
    return [[mul(x, y) for y in range(q)] for x in range(q)]

def trace(word, M):
    # Right-multiply each row (P,Q) by S(d), giving (dXP+Q,P).
    def step(P, Q, table):
        out = [0] + [table[c] for c in P]
        for i, c in enumerate(Q):
            out[i] ^= c
        return out, P
    A, B, C, D = [1], [0], [0], [1]
    for d in word:
        A, B = step(A, B, M[d])
        C, D = step(C, D, M[d])
    for i, c in enumerate(D):
        A[i] ^= c
    return [(i, c) for i, c in enumerate(A) if c]

def replay(word, M):
    n = len(word)
    k = 2*n - 4
    # Retain one extra coordinate to locate the first failure to close.
    L, R = bytearray(k+2), bytearray(k+2)
    vertices = []
    for t, d in enumerate(word * 2):
        side = t % 2
        moving, fixed = (R, L) if side else (L, R)
        vertices.append((side, bytes(moving[:k+1])))
        moving[0] ^= d
        for i in range(2, k+2):
            rhs = M[R[0]][L[i-2]] if i % 4 >= 2 else M[L[0]][R[i-2]]
            moving[i] = fixed[i] ^ rhs
            if i == 2 and not side:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all((L[i] ^ R[i]) ==
                   (M[R[0]][L[i-2]] if i % 4 >= 2 else M[L[0]][R[i-2]])
                   for i in range(2, k+2))
    assert not any(L[:k+1]) and not any(R[:k+1])
    counts = tuple(len({v for side, v in vertices if side == h}) for h in (0, 1))
    assert counts == (n, n)
    if k-1 >= 2:
        assert len({(side, v[:-1]) for side, v in vertices}) == 2*n
    return counts, (L[k+1], R[k+1])

for mod in (0b111, 0b1011, 0b10011):
    M = field(mod)
    q = len(M)
    checked = 0
    for a, r, R in product(range(2, q), (1, 2, 4, 8, 16), (1, 2, 4, 8, 16)):
        b = a ^ 1
        K, L = [a] + [1]*(r-1), [b] + [1]*(R-1)
        assert trace(K, M) == [(r, a)] and trace(L, M) == [(R, b)]
        for j in range(1, 5):
            s = (1 << j) - 1
            c = b
            for _ in range(s):
                c = M[a][c]
            assert trace(K*s + L, M) == [(s*r + R, c)], (q, a, r, R, j)
            checked += 1
    print(f"q={q}: {checked} exact monomial trace checks passed")

    cases = {4: [(2, 1, 128), (2, 1, 256)],
             8: [(3, 1, 128), (3, 2, 32)],
             16: [(3, 16, 1), (4, 8, 16)]}[q]
    for j, r, R in cases:
        a, b = 2, 3
        s = (1 << j) - 1
        w = ([a] + [1]*(r-1))*s + [b] + [1]*(R-1)
        n = len(w)
        tr = trace(w, M)
        counts, extra = replay(w, M)
        print(f"q={q} j={j} r={r} R={R} n={n} k={2*n-4}: "
              f"trace_support={tr}, closed_at_zero=True, "
              f"distinct_L_R={counts}, next_coordinate_L_R={extra}")
```
