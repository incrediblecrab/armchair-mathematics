```python
from collections import Counter
from itertools import product

def triples(M):
    return [(d, b, M-d-b) for d in range(3, M, 2)
            for b in range(3, M-d-1, 2)]

def tree(t, u):
    children = [[]]
    def path(v, length):
        for _ in range(length):
            child = len(children)
            children[v].append(child)
            children.append([])
            v = child
        return v
    path(0, 1)
    path(0, 1)
    for d, b, c in (t, u):
        f = path(0, d)
        path(f, b)
        path(f, c)
    return children

def two_block(T):
    n = len(T)
    size = [1]*n
    for v in reversed(range(n)):
        size[v] += sum(size[u] for u in T[v])
    return len({min(s, n-s) for s in size[1:]}) == n//2

# Coefficient of z in the cut sum with block weight W[s] mod z^2.
def marked_count(T, W):
    dp = {}
    for v in reversed(range(len(T))):
        D = {1: (1, 0)}
        for u in T[v]:
            F = {}
            for i, (x, y) in D.items():
                for j, (a, b) in dp.pop(u).items() if False else options[u].items():
                    r, s = F.get(i+j, (0, 0))
                    F[i+j] = (r+x*a, s+x*b+y*a)
            D = F
        a = b = 0
        for i, (x, y) in D.items():
            r, s = W[i]
            a += x*r
            b += x*s+y*r
        # j=0 means cut the parent edge; j>0 means keep it.
        D[0] = (a, b)
        dp[v] = D
    return dp[0][0][1]

# Use a single state map for both the cut and keep options.
options = {}
def compute(T, W):
    options.clear()
    for v in reversed(range(len(T))):
        D = {1: (1, 0)}
        for u in T[v]:
            F = {}
            for i, (x, y) in D.items():
                for j, (a, b) in options[u].items():
                    r, s = F.get(i+j, (0, 0))
                    F[i+j] = (r+x*a, s+x*b+y*a)
            D = F
        A = sum(x*W[i][0] for i, (x, y) in D.items())
        B = sum(x*W[i][1]+y*W[i][0] for i, (x, y) in D.items())
        D[0] = (A, B)
        options[v] = D
    return options[0][0][1]

for m in (3, 2):
    n, k = 12*m+1, 6*m-1
    W = [(0, 0) if s < 2 else ((0, s) if s % 2 else (-2, 0))
         for s in range(n+1)]
    targets = [(6, 7), (4, 5), (10, 17)] if m == 3 else [(4, 5)]
    marks = [[(int(s == a), int(s == b)) for s in range(n+1)] for a, b in targets]
    groups, cover, residual = Counter(), Counter(), Counter()
    for t, u in product(triples(6*m), triples(6*m-2)):
        T = tree(t, u)
        assert len(T) == n
        passes = two_block(T)
        coeff = (-1)**k * compute(T, W)
        groups[passes, coeff >= 0] += 1
        residual[coeff - (4*(t[2]+u[2]) - 2*n + 9)] += 1
        if passes:
            counts = tuple(compute(T, w) for w in marks)
            cover[counts.index(0) if 0 in counts else None] += 1
            if coeff >= 0:
                print("positive survivor:", t, u, "coefficient:", coeff,
                      "witness-type multiplicities:", counts)
    print("m:", m, "groups (two-block pass, nonnegative):", dict(groups),
          "targets (repeated part, unique part):", targets,
          "first absent target:", dict(cover), "coefficient formula residual:", dict(residual))
```
