```python
from itertools import combinations

D = 20
n = 4
cells = [(i, c) for i in range(1, D + 1) for c in range(1, 2*n)
         if (i + c) % 2 == 1]

def heaviest(occupied):
    best = []
    peak = 0
    for (c, i), f in sorted(occupied.items()):
        prefix = 0
        for d, j, weight in best:
            if d < c and abs(i - j) <= c - d and weight > prefix:
                prefix = weight
        weight = prefix + f
        best.append((c, i, weight))
        peak = max(peak, weight)
    return peak

def array_counts(b):
    k = sum(b)
    fixed = {(1, 0): b[0], (7, 0): b[4]}
    fixed.update({(2*c, -1): b[c] for c in range(1, n)})
    occupied = {cell: f for cell, f in fixed.items() if f}
    counts = [0] * (D + 1)
    assert heaviest(occupied) == k

    def visit(first, size):
        counts[size] += 1
        for t in range(first, len(cells)):
            i, c = cells[t]
            if size + i > D:
                break
            for f in range(1, min(k, (D - size) // i) + 1):
                occupied[c, i] = f
                if heaviest(occupied) > k:
                    break
                visit(t + 1, size + i*f)
            del occupied[c, i]

    visit(0, 0)
    return counts

def product_counts(b):
    M = 2*sum(b) + 2*n
    lam = [0] + [sum(b[i:]) for i in range(1, n + 1)]
    theta = []
    for i, j in combinations(range(1, n + 1), 2):
        theta.extend((lam[i] - lam[j] - i + j,
                      lam[i] + lam[j] + 2*n - i - j + 1))

    # power[d] is the net exponent of (1-q^d).
    power = [0] + [-(n - 1) - int(d % 2 == 0) for d in range(1, D + 1)]
    for d in range(M, D + 1, M):
        power[d] += n
    for a in theta:
        assert 0 < a < M
        for start in (a, M - a):  # retain both factors even if a == M-a
            for d in range(start, D + 1, M):
                power[d] += 1

    p = [1] + [0]*D
    for d in range(1, D + 1):
        for _ in range(max(0, power[d])):
            for j in range(D, d - 1, -1):
                p[j] -= p[j - d]
        for _ in range(max(0, -power[d])):
            for j in range(d, D + 1):
                p[j] += p[j - d]
    return sorted(theta), p

for k in (3, 4, 5):
    A, B = (k-3, 3, 0, 0, 0), (k-2, 1, 0, 0, 1)
    expA, pA = product_counts(A)
    expB, pB = product_counts(B)
    print(f"k={k}, theta(A)={expA}, theta(B)={expB}", flush=True)
    for name, b, p in (("A", A, pA), ("B", B, pB)):
        lhs = array_counts(b)
        print(name, b, "array counts N=0..20:", lhs)
        print("product:", p)
        print("mismatches (N, array, product):",
              [(N, x, y) for N, (x, y) in enumerate(zip(lhs, p)) if x != y],
              flush=True)
```
