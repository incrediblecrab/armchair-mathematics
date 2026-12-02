```python
from time import monotonic

def denominator_power(n, v):
    return n - 1 + (v % 2 == 0)

def unrestricted(n, N):
    a = [1] + [0] * N
    for v in range(1, N + 1):
        for _ in range(denominator_power(n, v)):
            for d in range(v, N + 1):
                a[d] += a[d - v]
    return a

def array_counts(b, N):
    n, k = len(b) - 1, sum(b)
    m = 2 * n - 1
    # A path touching a size above cut stays at positive sizes > N//(k+1).
    # If its sum exceeded k, its parts alone would weigh more than N.
    cut = min(N, N // (k + 1) + m - 1)
    bits = max(unrestricted(n, N)).bit_length()
    digit = (1 << bits) - 1
    width = max(1, k.bit_length())
    field = (1 << width) - 1
    high = width * (m - 1)
    lowmask = (1 << high) - 1

    # Polynomial coefficient of weight d is in digit N-d; shifting right
    # adds weight and truncates. Each digit is bounded by the unrestricted count.
    states = {0: 1 << (N * bits)}
    # On a diagonal the zero-based row r has size s+r. Its predecessors
    # are in row r-1 of this diagonal and of the preceding (s+2) diagonal.
    for s in range(cut - cut % 2, -m, -2):
        for r in range(m):
            v = s + r
            if v == -1:
                fixed = b[(r + 1) // 2]
            elif v == 0:
                fixed = (b[0] if r == 0 else 0) + (b[-1] if r == m - 1 else 0)
            elif 1 <= v <= cut:
                fixed = None
            else:
                fixed = 0

            shift = width * r
            clear = lowmask ^ (field << shift) if r < m - 1 else lowmask
            step = max(0, v) * bits
            nxt = {}
            get = nxt.get
            for key, poly in states.items():
                pred = key >> high
                if v < -1:
                    pred = 0  # no vertex here
                if fixed is not None and pred + fixed > k:
                    continue
                bare = key & clear

                if r == m - 1:
                    if fixed is None:
                        term = poly
                        for _ in range(k - pred):
                            term >>= step
                            if not term:
                                break
                            poly += term
                    nxt[bare] = get(bare, 0) + poly
                else:
                    old = (key >> shift) & field
                    start = pred if fixed is None else pred + fixed
                    end = k if fixed is None else start
                    for h in range(start, end + 1):
                        dest = bare | (h << shift) | (max(old, h) << high)
                        nxt[dest] = get(dest, 0) + poly
                        if fixed is None:
                            poly >>= step
                            if not poly:
                                break
            states = nxt

    total = sum(states.values())
    a = [(total >> ((N - d) * bits)) & digit for d in range(N + 1)]
    for v in range(cut + 1, N + 1):
        for _ in range(denominator_power(n, v)):
            for d in range(v, N + 1):
                a[d] += a[d - v]
    return a

def normalize(a, n):
    z = a.copy()
    for v in range(1, len(z)):
        for _ in range(denominator_power(n, v)):
            for d in range(len(z) - 1, v - 1, -1):
                z[d] -= z[d - v]
    return z

def paper_product(b, N):
    n = len(b) - 1
    M = 2 * (sum(b) + n)
    lam = [sum(b[i:]) for i in range(1, n + 1)]
    mult = [0] * M
    mult[0] = n
    for i in range(n):
        for j in range(i + 1, n):
            for e in (lam[i] - lam[j] + j - i,
                      lam[i] + lam[j] + 2 * n - i - j - 1):
                assert 0 < e < M
                mult[e] += 1
                mult[M - e] += 1
    a = [1] + [0] * N
    for v in range(1, N + 1):
        exp = mult[v % M] - denominator_power(n, v)
        for _ in range(max(exp, 0)):
            for d in range(N, v - 1, -1):
                a[d] -= a[d - v]
        for _ in range(max(-exp, 0)):
            for d in range(v, N + 1):
                a[d] += a[d - v]
    return a

for b, N in [((0, 1, 0, 1), 60), ((0, 1, 0, 0, 1), 72)]:
    n = len(b) - 1
    scaled = tuple(3 * x + (1 if i in (0, n) else 2) for i, x in enumerate(b))
    norms = []
    for boundary in (b, scaled):
        t = monotonic()
        a = array_counts(boundary, N)
        p = paper_product(boundary, N)
        first = next(((d, a[d], p[d]) for d in range(N + 1) if a[d] != p[d]), None)
        print("boundary", boundary, "N", N, "first array/product mismatch", first,
              "array at N/2,N", (a[N // 2], a[N]), "seconds", round(monotonic()-t, 2),
              flush=True)
        norms.append(normalize(a, n))
    base, large = norms
    failures = [(d, large[d], base[d // 3] if d % 3 == 0 else 0)
                for d in range(N + 1)
                if large[d] != (base[d // 3] if d % 3 == 0 else 0)]
    print("normalized comparisons", N + 1, "failures", failures,
          "scaled coefficients at 0,3,...,N", large[::3], flush=True)
```
