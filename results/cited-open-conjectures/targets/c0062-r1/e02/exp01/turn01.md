```python
from itertools import accumulate, combinations, permutations, product
from math import comb
from collections import Counter

G = (1, 2, 2, 1)
grid = list(product(*(range(g + 1) for g in G)))

# Dense integer polynomials in ascending degree; D entries are sparse.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def add(out, p, shift=0, scale=1):
    if not scale or not p:
        return
    n = len(p) + shift
    if n > len(out):
        out.extend([0] * (n - len(out)))
    for i, x in enumerate(p, shift):
        out[i] += scale * x

def mul(a, b):
    out = []
    for i, x in enumerate(b):
        add(out, a, i, x)
    return trim(out)

def exact_div(p, den):
    p = trim(p[:])
    h = max(den)
    assert den[h] == 1
    quot = [0] * max(0, len(p) - h)
    for i in range(len(quot) - 1, -1, -1):
        c = quot[i] = p[h + i]
        if c:
            for j, b in den.items():
                p[j + i] -= c * b
    assert not any(p), "nonzero polynomial remainder"
    return trim(quot)

def hook_factor(lam, k):
    p = [1]
    for i, row in enumerate(lam):
        for j in range(1, row + 1):
            h = k * (row - j) + sum(r >= j for r in lam[i+1:]) + 1
            s = list(accumulate([0] + p))
            p = [s[min(d+1, len(p))] - s[max(0, d-h+1)]
                 for d in range(len(p) + h - 1)]
    return p

def root_kernel(kostant=False):
    dp = {(0, 0, 0, 0): [1]}
    for i, j in combinations(range(5), 2):
        nxt = {}
        for u, p in dp.items():
            cap = min(G[l] - u[l] for l in range(i, j))
            for r in range(cap + 1):
                v = tuple(x + r * (i <= l < j) for l, x in enumerate(u))
                out = nxt.setdefault(v, [])
                add(out, p, r)
                if r and not kostant:
                    add(out, p, r-1, -1)
        dp = nxt
    return dp

delta = root_kernel()
kostant = root_kernel(True)

def eig(v, k):
    return Counter(k * x + 4 - i for i, x in enumerate(v))

def operator_row(v, states, k):
    row = {}
    for a, rho, gap in states:
        for i in range(5):
            if any(a[j] < v[j] for j in range(i)):
                continue
            if any(a[j] > v[j] for j in range(i+1, 5)):
                continue
            left = sum(a[j] != v[j] for j in range(i))
            right = sum(a[j] != v[j] for j in range(i+1, 5))
            # The star at i contributes
            # t^(k*a_i + 4-i-right) (1-t)^left (t-1)^right.
            power = k * a[i] + 4 - i - right
            entry = row.setdefault(rho, Counter())
            for b in range(left + right + 1):
                entry[power + b] += (-1)**(right+b) * comb(left+right, b)
    return {rho: {i: x for i, x in e.items() if x}
            for rho, e in row.items() if any(e.values())}

for m in (2, 3, 4):
    lam = (4*m, 3*m, 2*m, m, 0)
    mu = (4*m-1, 3*m-1, 2*m, m+1, 1)
    raw = []
    for g in grid:
        h = (0,) + g + (0,)
        a = tuple(lam[i] + h[i] - h[i+1] for i in range(5))
        if min(a) >= 0:
            raw.append((a, tuple(sorted(a, reverse=True)), g))
    parts = {a for a, rho, g in raw if a == rho}
    states = [(a, rho, g) for a, rho, g in raw if rho in parts]
    order = sorted(parts, reverse=True)
    assert order[0] == lam and order[-1] == mu

    # Independent Schur control at k=1: Weyl alternating formula for K.
    L = tuple(x + 4-i for i, x in enumerate(lam))
    M = tuple(x + 4-i for i, x in enumerate(mu))
    K = []
    for perm in permutations(range(5)):
        u = tuple(accumulate(L[perm[i]] - M[i] for i in range(5)))[:-1]
        if min(u) < 0:
            continue
        assert u in kostant
        inversions = sum(perm[i] > perm[j] for i, j in combinations(range(5), 2))
        add(K, kostant[u], scale=(-1)**inversions)

    for k in (1, 2, 3, 5):
        F = hook_factor(lam, k)
        C = {lam: F}
        for v in order:
            row = operator_row(v, states, k)
            assert row.pop(v) == eig(v, k)
            assert all(rho > v for rho in row)
            if v == lam:
                continue
            numerator = []
            for rho, entry in row.items():
                for j, c in entry.items():
                    add(numerator, C[rho], j, c)
            den = eig(lam, k)
            den.subtract(eig(v, k))
            C[v] = exact_div(numerator, {j: c for j, c in den.items() if c})

        A = []
        for a, rho, g in states:
            weight = delta[tuple(b-x for b, x in zip(G, g))]
            for j, c in enumerate(weight):
                add(A, C[rho], j, c)
        trim(A)
        if k == 1:
            assert A == mul(F, K)
            print("m", m, "interval", len(parts), "Schur control K ascending", K, flush=True)
            continue
        lo = next(i for i, c in enumerate(A) if c)
        hi = len(A) - 1
        neg = [(i, c) for i, c in enumerate(A) if c < 0]
        print("m,k", (m,k), "support bounds", (lo,hi),
              "interior zeros", A[lo:].count(0), "negative count", len(neg),
              "first negative", neg[:1], "low three", A[lo:lo+3],
              "high three ascending", A[-3:], "A(1)", sum(A), flush=True)
```
