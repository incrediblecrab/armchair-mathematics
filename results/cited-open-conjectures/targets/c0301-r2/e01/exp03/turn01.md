```python
D = 24
cases = [(8, 2, 6), (10, 2, 7), (12, 2, 9)]

def path_max(n, a, b, row, size, frequency):
    m = 2*n - 1
    occupied = {(2*a, -1): 1, (2*b, -1): 1, (row, size): frequency}
    # Any path hitting an occupied cell stays within m-1 steps of its size.
    prev = {}
    for c in range(1, m + 1):
        curr = {}
        for i in range(-1, size + m):
            if (c + i) % 2:
                best = max((prev[j] for j in (i-1, i+1) if j in prev), default=0)
                curr[i] = best + occupied.get((c, i), 0)
        prev = curr
    return max(prev.values())

for n, a, b in cases:
    c, lo, hi = a+b, b-a-1, b-a+1
    maxima = (path_max(n, a, b, c, lo, 1), path_max(n, a, b, c, hi, 2))
    print((n, a, b), "row, singleton size, double size:", (c, lo, hi),
          "maximum path sums:", maxima, flush=True)
    assert maxima == (3, 2)

def level_one(cells, charge):
    # Two allowed vertices can share a path iff their size difference
    # is at most their row distance. Parity is automatic.
    eligible = [(s, c, digit) for s, c, digit in cells if s+1 > abs(c-2*charge)]
    by_weight = [[] for _ in range(D+1)]
    support = []
    def visit(start, weight, key):
        by_weight[weight].append(key)
        for j in range(start, len(eligible)):
            s, c, digit = eligible[j]
            if weight+s > D:
                break
            if all(s-t > abs(c-r) for t, r in support):
                support.append((s, c))
                visit(j+1, weight+s, key+digit)
                support.pop()
    visit(0, 0, 0)
    return by_weight

def product(n, a, b):
    M = 2*n + 4
    lam = [int(i <= a) + int(i <= b) for i in range(n+1)]
    # e[d] is the net exponent of (1-q^d).
    e = [0] + [n*int(d % M == 0) - (n-1) - int(d % 2 == 0)
               for d in range(1, D+1)]
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for u in (lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j+1):
                assert 0 < u < M
                for start in (u, M-u):  # Keep both factors even if equal.
                    for d in range(start, D+1, M):
                        e[d] += 1
    p = [1] + [0]*D
    for d in range(1, D+1):
        for _ in range(max(e[d], 0)):
            for h in range(D, d-1, -1):
                p[h] -= p[h-d]
        for _ in range(max(-e[d], 0)):
            for h in range(d, D+1):
                p[h] += p[h-d]
    return p

for n, a, b in cases:
    coords = [(s, c) for s in range(1, D+1) for c in range(1, 2*n) if (s+c) % 2]
    # One base-4 digit per positive-frequency cell; adding two keys cannot carry.
    cells = [(s, c, 1 << (2*j)) for j, (s, c) in enumerate(coords)]
    digit = {(s, c): v for s, c, v in cells}
    A, B = level_one(cells, a), level_one(cells, b)
    lhs, raw = [], []
    for N in range(D+1):
        sums = {x+y for w in range(N+1) for x in A[w] for y in B[N-w]}
        lhs.append(len(sums))
        raw.append(sum(len(A[w])*len(B[N-w]) for w in range(N+1)))
        if N == b-a-1:
            assert digit[b-a-1, a+b] not in sums
        if N == 2*(b-a+1):
            assert 2*digit[b-a+1, a+b] in sums
    rhs = product(n, a, b)
    print((n, a, b), "LHS degrees 0..24:", lhs)
    print("degree 24 (decompositions, distinct arrays, RHS):", (raw[D], lhs[D], rhs[D]))
    print("all differences (degree, LHS, RHS):",
          [(N, x, y) for N, (x, y) in enumerate(zip(lhs, rhs)) if x != y], flush=True)
```
