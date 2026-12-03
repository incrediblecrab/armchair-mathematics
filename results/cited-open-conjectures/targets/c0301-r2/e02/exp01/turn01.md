```python
from itertools import combinations

def branch_counts(k, N):
    # Bound every coefficient by the unrestricted parity-allowed partition count.
    unrestricted = [1] + [0] * N
    for d in range(1, N + 1):
        for _ in range(2 if d % 2 else 3):
            for j in range(d, N + 1):
                unrestricted[j] += unrestricted[j - d]
    bits = max(unrestricted).bit_length()
    mask = (1 << (bits * (N + 1))) - 1
    digit = (1 << bits) - 1

    # State at even t: outer frequencies a,b and incoming scores L(t-1),R(t-1).
    states = [(a, b, l, r) for l in range(k + 1) for r in range(k - l + 1)
              for a in range(l + 1) for b in range(r + 1)]
    arcs = []
    for a, b, l, r in states:
        choices = []
        for j, (A, B, L, R) in enumerate(states):
            v, w = L - max(a, A), R - max(b, B)
            h = k - max(l, L) - max(r, R)
            if min(v, w, h) >= 0:
                choices.append((j, v + w, A + B, h))
        arcs.append(choices)

    # Evaluate the forward scan's suffixes backwards to reuse them for all boundaries.
    tail = [1] * len(states)
    for t in range(N + 2, -1, -2):
        extended = []
        for p in tail:
            row = [p]
            for u in range(1, k + 1):
                term = p << (bits * t * u) if 0 < t * u <= N else 0
                row.append((row[-1] + term) & mask)
            extended.append(row)
        new = []
        for choices in arcs:
            p = 0
            for j, odd, outer, h in choices:
                weight = (t + 1) * odd + (t + 2) * outer
                if weight <= N:
                    p += extended[j][h] << (bits * weight)
            new.append(p & mask)
        tail = new

    def unpack(p):
        return [(p >> (bits * d)) & digit for d in range(N + 1)]
    return {s: unpack(p) for s, p in zip(states, tail)}

def product_counts(boundary, N):
    M = 2 * sum(boundary) + 6
    lam = [None] + [sum(boundary[i:]) for i in range(1, 4)]
    exponent = [3 * (d % M == 0) - 2 - (d % 2 == 0) for d in range(N + 1)]
    for i, j in combinations(range(1, 4), 2):
        for a in (lam[i] - lam[j] - i + j, lam[i] + lam[j] + 7 - i - j):
            assert 0 < a < M
            for residue in (a, M - a):  # Keep both even if a = M/2.
                for d in range(residue, N + 1, M):
                    exponent[d] += 1
    p = [1] + [0] * N
    for d in range(1, N + 1):
        for _ in range(abs(exponent[d])):
            if exponent[d] > 0:
                for j in range(N, d - 1, -1):
                    p[j] -= p[j - d]
            else:
                for j in range(d, N + 1):
                    p[j] += p[j - d]
    return p

total = bad = 0
first = None
for k in range(3, 7):
    M = 2 * k + 6
    N = 4 * M
    counts = branch_counts(k, N)
    boundaries = both = failures = 0
    for a in range(1, k):
        for b in range(k - a):
            for c in range(k - a - b):
                d = k - a - b - c
                if b + c == 0:
                    continue
                boundary = (a, b, c, d)
                lhs = counts[a, d, a + b, c + d]
                rhs = product_counts(boundary, N)
                boundaries += 1
                both += int(b > 0 and c > 0)
                for degree, (x, y) in enumerate(zip(lhs, rhs)):
                    if x != y:
                        failures += 1
                        candidate = (degree, boundary, x, y)
                        if first is None or candidate < first:
                            first = candidate
                if boundary == (1, 1, k - 3, 1):
                    print("boundary", boundary, "degrees", list(range(M, N + 1, M)),
                          "path counts", lhs[M::M], "product", rhs[M::M])
    total += boundaries * (N + 1)
    bad += failures
    print("level", k, "boundaries", boundaries, "both interiors positive", both,
          "through", N, "comparisons", boundaries * (N + 1), "unequal", failures)
print("total comparisons", total, "unequal", bad,
      "first mismatch (degree, boundary, path count, product)", first)
```
