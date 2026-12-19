```python
from math import comb
import numpy as np

M = range(64)
pc = [x.bit_count() for x in M]
rev = [int(f"{x:06b}"[::-1], 2) for x in M]
P = 2470802868028531

def T(n, k):
    return sum(comb(n, j) for j in range(k, n + 1))

def K(n):
    r = n - ((n - 12) % 2)
    return (1 << (n - r)) * T(r, (r + 12) // 2)

products = {m: K(m) * K(62 - m) for m in range(12, 51)}
assert max(products.values()) == P
print("product", P, "splits", [m for m in products if products[m] == P])

# A maximal table is self-dual: at a slack mask x with maximal
# |x|-2f(x), increasing f(x) by 1 cannot violate an edge. Any edge
# blocking the increase leads to another slack mask with potential +1
# (compare f with the feasible majorant g(x)=-f(63^x)).
#
# Sort a towards high bits and b towards low bits. Each pairwise shift
# places max/min on swapped masks, preserving the edge constraints and
# self-duality; it aligns the larger a(x) with the larger b(63^x).
# Iteration terminates by the sum of the signed mask-index potentials.
#
# For a shifted self-dual table let k=f(63)=-f(0). For k=1, U={f=1}
# is a nonempty shifted increasing 2-intersecting family, and determines
# f. Conversely any such U works. For k=2 use the involution
# f(x) -> |x|-3-f(rev(x)); k=0 and 3 have only one table each.
succ, conflict = [], []
for x in M:
    s = {x | (1 << i) for i in range(6) if not (x >> i) & 1}
    s.update(x ^ (3 << i) for i in range(5) if ((x >> i) & 3) == 1)
    succ.append(sum(1 << y for y in s))
    conflict.append(sum(1 << y for y in M if (x & y).bit_count() < 2))

groups = [[(0,) * 64], [], [], [tuple(t - 3 for t in pc)]]

def branch(x, U):
    if x < 0:
        if U:
            f = tuple(((U >> y) & 1) - ((U >> (63 ^ y)) & 1) for y in M)
            groups[1].append(f)
            groups[2].append(tuple(pc[y] - 3 - f[rev[y]] for y in M))
        return
    branch(x - 1, U)
    if pc[x] >= 2 and not (succ[x] & ~U) and not (conflict[x] & U):
        branch(x - 1, U | (1 << x))

branch(63, 0)
print("canonical table counts by k:", list(map(len, groups)), flush=True)
for k, group in enumerate(groups):
    assert len(set(group)) == len(group)
    for f in group:
        assert f[63] == k and all(f[x] == -f[63 ^ x] for x in M)
        assert all(0 <= f[x | (1 << i)] - f[x] <= 1 for x in M for i in range(6))
        assert all(f[y] >= f[x] for x in M for y in M if (succ[x] >> y) & 1)

tails = [T(28, 20 - v) for v in range(-3, 4)]
assert 64 * max(tails)**2 < 2**63
A = [np.array([[tails[f[x]+3] for x in M] for f in group], dtype=np.int64)
     for group in groups]
B = [np.array([[tails[f[rev[63 ^ x]]+3] for x in M] for f in group], dtype=np.int64)
     for group in groups]

# Integer branch-and-bound over pairs of table blocks: prune a whole
# rectangle if the dot product of its coordinatewise maxima is too small.
def maximize(X, Y):
    best = int(X[0] @ Y[0])
    witness = (0, 0)
    ties = pruned = tested = 0
    for i in range(0, len(X), 32):
        xx = X[i:i+32]
        hi = xx.max(axis=0)
        for j in range(0, len(Y), 32):
            yy = Y[j:j+32]
            if int(hi @ yy.max(axis=0)) < best:
                pruned += len(xx) * len(yy)
                continue
            z = xx @ yy.T
            tested += z.size
            top = int(z.max())
            if top > best:
                best = top
                u, v = np.unravel_index(z.argmax(), z.shape)
                witness = (i + int(u), j + int(v))
                ties = 0
            if top == best:
                ties += int(np.count_nonzero(z == best))
    assert tested + pruned == len(X) * len(Y)
    return best, witness, ties, pruned, tested

def certify(a, b):
    # Recount by first-block omissions and last-block ones.
    size = sum(sum(comb(28, i) for i in range(9 + a[x])) *
               sum(comb(28, j) for j in range(9 + b[63 ^ x])) for x in M)
    ones = [pc[x & y] + max(0, 12 - a[x] - a[y]) for x in M for y in M]
    zeros = [pc[63 ^ (x | y)] + max(0, 12 - b[63 ^ x] - b[63 ^ y])
             for x in M for y in M]
    assert len(ones) == len(zeros) == 4096 and min(ones) >= 12 and min(zeros) >= 12
    return size, min(ones), min(zeros)

maxima = []
for k in range(4):
    row = []
    for l in range(4):
        size, (i, j), ties, pruned, tested = maximize(A[k], B[l])
        a = groups[k][i]
        b = tuple(groups[l][j][rev[x]] for x in M)
        cert = certify(a, b)
        assert cert[0] == size
        row.append(size)
        print((k,l), "max", size, "ties", ties, "pruned/tested", (pruned,tested),
              "min ones/zeros", cert[1:], flush=True)
        if size > P:
            print("COUNTEREXAMPLE mask order 0..63: a =", list(a), "b =", list(b), flush=True)
    maxima.append(row)
opt = max(map(max, maxima))
print("class maximum", opt, "strict target", P+1, "feasible", opt >= P+1)
```
