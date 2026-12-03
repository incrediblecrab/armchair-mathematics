```python
from functools import cache
from math import prod
import numpy as np

@cache
def splits(total, colors):
    if colors == 1:
        return [(total,)]
    return [(v,) + tail for v in range(total + 1)
            for tail in splits(total - v, colors - 1)]

@cache
def options(total, colors):
    return np.array(splits(total, colors), dtype=np.int16)

def experiment(n, s):
    B, d, m = 8*s + 6, 2*s + 1, 2*n - 1
    boundary = [s] + [2*s]*(n-1) + [s]
    k = sum(boundary)
    M = 2*k + 2*n
    colors = lambda j: n - (j % 2)

    # Count numerator factors by residue, retaining both halves of each theta.
    lam = [sum(boundary[i:]) for i in range(1, n+1)]
    residues = [0]*M
    residues[0] = n
    for i in range(n):
        for j in range(i+1, n):
            for a in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+2*n-i-j-1):
                assert 0 < a < M
                residues[a] += 1
                residues[M-a] += 1
    assert all(residues[t % M] == (colors(t//d) if t % d == 0 else 0)
               for t in range(1, M+1))

    # Column u of zero-based row r has label 2u - (r mod 2).
    # All paths meeting a nonzero entry stay below or at B+2n.
    width = (B+2*n)//2 + 1
    tally = np.zeros((B+1, 4), dtype=np.int64)
    rows = [np.arange(parity, m, 2) for parity in (0, 1)]

    def classify(N, groups):
        count = prod(len(opts) for _, opts in groups)
        for start in range(0, count, 4096):
            ranks = np.arange(start, min(start+4096, count), dtype=np.int64)
            f = np.zeros((m, width, len(ranks)), dtype=np.int16)
            f[0, 0] = f[-1, 0] = s
            f[1::2, 0] = 2*s
            # Mixed-radix digits select independent colour splits for each size.
            for j, opts in groups:
                ranks, digit = np.divmod(ranks, len(opts))
                f[rows[j % 2], (j+1)//2, :] = opts[digit].T
            cap = f[:, 1:, :].max(axis=(0, 1)) <= 2*s

            p = f[0].copy()
            for r in range(1, m):
                if r % 2:
                    p[1:] = np.maximum(p[1:], p[:-1])
                else:
                    p[:-1] = np.maximum(p[:-1], p[1:])
                p += f[r]
            path = p.max(axis=0) <= k
            # Categories: neither, path only, cap only, both.
            tally[N] += np.bincount(path.astype(np.int8) + 2*cap, minlength=4)

    def visit(N, least_size, groups):
        classify(N, groups)
        for j in range(least_size, B-N+1):
            for a in range(1, (B-N)//j+1):
                visit(N+j*a, j+1, groups+[(j, options(a, colors(j)))])

    visit(0, 1, [])

    # Independent truncated products check coverage and cap counts at every N.
    unrestricted = [1] + [0]*B
    rhs = [1] + [0]*B
    for j in range(1, B+1):
        for _ in range(colors(j)):
            for N in range(j, B+1):
                unrestricted[N] += unrestricted[N-j]
                rhs[N] += rhs[N-j]
        for _ in range(residues[j % M]):
            for N in range(B, j-1, -1):
                rhs[N] -= rhs[N-j]

    path_only, cap_only, both = tally[:, 1:].T
    assert tally.sum(axis=1).tolist() == unrestricted
    assert (cap_only+both).tolist() == rhs
    print("boundary", boundary, "N=0..", B)
    print("path_only", path_only.tolist())
    print("cap_only ", cap_only.tolist())
    print("RHS      ", rhs)
    print("coefficient mismatches (N,LHS,RHS)",
          [(N, int(path_only[N]+both[N]), rhs[N]) for N in range(B+1)
           if path_only[N] != cap_only[N]], flush=True)

for s in (1, 2):
    for n in (3, 4):
        experiment(n, s)
```
