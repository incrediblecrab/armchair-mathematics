```python
from collections import defaultdict

def row_options(first_size, D, k):
    options = [(0, 0, False)]
    for i in range(first_size, D + 1, 2):
        unit = 1 << (8 * (i + 1))
        options = [
            (w + i*f, row + unit*f, over or f > 2)
            for w, row, over in options
            for f in range(min(k, (D - w) // i) + 1)
        ]
    return sorted(options)

def path_counts(n, D):
    m, k = 2*n - 1, 2*n
    # Any path meeting a nonzero cell stays at indices <= D + m - 1.
    # Byte i+1 records the maximum path sum ending at index i.
    width = D + m + 2
    mask = (1 << (8*width)) - 1
    ones = mask // 255
    guard = 128 * ones
    threshold = (127 - k) * ones
    options = {s: row_options(s, D, k) for s in (1, 2)}
    states = [defaultdict(int) for _ in range(D + 1)]
    states[0][(0, False)] = 1

    for c in range(1, m + 1):
        choices = options[2 if c % 2 else 1]
        boundary = (1 << 8 if c in (1, m) else 0) if c % 2 else 2
        nxt = [defaultdict(int) for _ in range(D + 1)]
        for w, bucket in enumerate(states):
            for (prev, over), count in bucket.items():
                left, right = (prev << 8) & mask, prev >> 8
                # Bytewise max(left, right); guard bits prevent cross-byte borrows.
                ge = ((left | guard) - right) & guard
                pick = ge | (ge - (ge >> 7))
                base = ((left & pick) | (right & ~pick)) + boundary
                for cost, row, row_over in choices:
                    if w + cost > D:
                        break
                    h = base + row
                    if (h + threshold) & guard:
                        continue
                    key = (h if c < m else 0, over or row_over)
                    nxt[w + cost][key] += count
        states = nxt

    intersection = [bucket.get((0, False), 0) for bucket in states]
    admissible_only = [bucket.get((0, True), 0) for bucket in states]
    return intersection, admissible_only

def capped_counts(n, D):
    a = [1] + [0]*D
    for i in range(1, D + 1):
        for _ in range(n - (i % 2)):
            for d in range(D, i - 1, -1):
                a[d] += a[d-i] + (a[d-2*i] if d >= 2*i else 0)
    return a

def check_theta_product(n):
    kvec = [1] + [2]*(n-1) + [1]
    M = 2*sum(kvec) + 2*n
    lam = [sum(kvec[i:]) for i in range(n+1)]
    numerator = [0]*M
    numerator[0] = n
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for u in (lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j+1):
                assert 0 < u < M
                numerator[u] += 1
                numerator[M-u] += 1
    for d in range(1, M+1):
        colours = n - d % 2
        assert colours - numerator[d % M] == colours * (d % 3 != 0)

for n, D in ((3, 20), (4, 20), (5, 14), (6, 14)):
    check_theta_product(n)
    both, ao = path_counts(n, D)
    capped = capped_counts(n, D)
    co = [c-b for c, b in zip(capped, both)]
    print(f"n={n}, k={2*n}, degrees=0..{D}", flush=True)
    print("admissible only:", ao)
    print("capped only:    ", co)
    print("mismatches (degree, admissible total, product coefficient):",
          [(d, both[d]+ao[d], capped[d]) for d in range(D+1) if ao[d] != co[d]])
    print("at cutoff (intersection, admissible total, product coefficient):",
          (both[D], both[D]+ao[D], capped[D]), flush=True)
```
