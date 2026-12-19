```python
from bisect import bisect_right
from collections import defaultdict
from itertools import combinations

N = 24
rows = 7

# A path starting above N+6 cannot reach any occupied or boundary vertex.
paths = [(i,) for i in range(0, N + rows, 2)]
for _ in range(rows - 1):
    paths = [p + (j,) for p in paths for j in (p[-1] - 1, p[-1] + 1)
             if j >= -1]

through = defaultdict(int)
for h, p in enumerate(paths):
    for c, i in enumerate(p, 1):
        through[c, i] |= 1 << h

cells = [(i, through[c, i]) for i in range(1, N + 1)
         for c in range(1, rows + 1) if (c + i) % 2 == 1]
sizes = [i for i, mask in cells]
stop = [bisect_right(sizes, r) for r in range(N + 1)]
assert all(mask for i, mask in cells)

def enumerate_arrays(K):
    k = sum(K)
    boundary = [(1, 0, K[0]), (2, -1, K[1]), (4, -1, K[2]),
                (6, -1, K[3]), (7, 0, K[4])]
    # S[j] marks paths whose current load is at least j.
    S = [(1 << len(paths)) - 1] + [0] * k
    for h, p in enumerate(paths):
        load = sum(v for c, i, v in boundary if p[c - 1] == i)
        for j in range(1, load + 1):
            S[j] |= 1 << h

    counts = [0] * (N + 1)

    def visit(first, w, S):
        counts[w] += 1
        for t in range(first, stop[N - w]):
            i, mask = cells[t]
            if S[k] & mask:
                continue
            if w + 2*i > N:
                counts[w + i] += 1
            else:
                new = (S[0],) + tuple(S[j] | (S[j - 1] & mask)
                                      for j in range(1, k + 1))
                visit(t, w + i, new)

    # Nondecreasing cell indices enumerate each frequency array exactly once.
    visit(0, 0, tuple(S))
    return counts

def product(K):
    M = 2 * sum(K) + 8
    L = [sum(K[i:]) for i in range(5)]
    args = sorted(a for i, j in combinations(range(1, 5), 2)
                  for a in (L[i] - L[j] - i + j, L[i] + L[j] + 9 - i - j))
    coeff = [1] + [0] * N
    for d in range(1, N + 1):
        e = 3 + int(d % 2 == 0) - 4 * int(d % M == 0)
        e -= sum(int((d - a) % M == 0) + int((d + a) % M == 0) for a in args)
        for _ in range(max(e, 0)):
            for w in range(d, N + 1):
                coeff[w] += coeff[w - d]
        for _ in range(max(-e, 0)):
            for w in range(N, d - 1, -1):
                coeff[w] -= coeff[w - d]
    return args, coeff

for k in range(2, 6):
    A, B = (k - 2, 2, 0, 0, 0), (k - 1, 0, 0, 1, 0)
    args, rhs = product(A)
    assert (args, rhs) == product(B)
    a, b = enumerate_arrays(A), enumerate_arrays(B)
    bad = [d for d in range(N + 1) if not (a[d] == b[d] == rhs[d])]
    print("k =", k, "A =", A, "B =", B, "theta exponents =", args)
    print("first mismatch (degree, A, B, product) =",
          (bad[0], a[bad[0]], b[bad[0]], rhs[bad[0]]) if bad else None)
    print("A coefficients [0..24] =", a)
    if a != b:
        print("B coefficients [0..24] =", b)
    if bad:
        print("product coefficients [0..24] =", rhs)
```
