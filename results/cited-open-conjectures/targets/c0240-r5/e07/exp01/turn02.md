```python
m = 4
n = 2 * m
N = 1 << m
full = N - 1

def rotate(a, t, k):
    return ((a << t) | (a >> (k - t))) & ((1 << k) - 1)

def fold(a):
    x, y = a & full, a >> m
    return x | y, x & y

for B in range(1 << n):
    P, Q = fold(B)
    for t in range(n):
        assert fold(rotate(B, t, n)) == (rotate(P, t % m, m), rotate(Q, t % m, m))

# Every possible shared witness W, including W empty and self-pairs S=T.
folds = [fold(W) for W in range(1 << n)]
pair_witnesses = fixed_mask_witnesses = 0
for S in range(1 << n):
    x = S & full
    p = x ^ (S >> m)
    for T in range(S + 1):
        y = T & full
        q = y ^ (T >> m)
        H = S & T
        W = H
        while True:
            P, Q = folds[W]
            assert not (Q & (p | q))
            pair_witnesses += 1
            if p == q:
                assert not (P & (x ^ y))
                fixed_mask_witnesses += 1
            if not W:
                break
            W = (W - 1) & H
print("n=8: shift identities, unordered pair/witness triples, fixed-mask triples:",
      n * (1 << n), pair_witnesses, fixed_mask_witnesses)

# Bit P in supported[H] means H contains some cyclic translate of P.
supported = [sum(1 << P for P in range(N)
                 if any(not (rotate(P, t, m) & ~H) for t in range(m)))
             for H in range(N)]
cube = 1 << N
agree = [cube - 1] * cube
intersect = [cube - 1] * cube
for F in range(1, cube):
    bit = F & -F
    x = bit.bit_length() - 1
    rest = F ^ bit
    a, b = agree[rest], intersect[rest]
    members = F
    while members:
        v = members & -members
        y = v.bit_length() - 1
        a &= supported[full ^ x ^ y]
        b &= supported[x & y]
        members ^= v
    agree[F], intersect[F] = a, b

lower = [sum(1 << x for x in range(N) if not (x & (1 << i))) for i in range(m)]
def compress(F, i):
    d = 1 << i
    move = F & lower[i] & ~(F >> d)
    return (F ^ move) | (move << d)

max_a, max_b = [0] * N, [0] * N
strict_steps = 0
for F in range(cube):
    size = F.bit_count()
    for i in range(m):
        C = compress(F, i)
        assert C.bit_count() == size and not (agree[F] & ~agree[C])
        strict_steps += agree[F] != agree[C]
    U = F
    for i in range(m):
        U = compress(U, i)
    assert all(compress(U, i) == U for i in range(m))
    assert agree[U] == intersect[U] and not (agree[F] & ~intersect[U])
    for P in range(N):
        if agree[F] >> P & 1:
            max_a[P] = max(max_a[P], size)
        if intersect[F] >> P & 1:
            max_b[P] = max(max_b[P], size)
assert max_a == max_b == [1 << (m - P.bit_count()) for P in range(N)]
print("m=4: families, single-coordinate compressions, strict agreement gains:",
      cube, m * cube, strict_steps)
print("exact maxima by quotient target mask 0..15:", max_a)
```
