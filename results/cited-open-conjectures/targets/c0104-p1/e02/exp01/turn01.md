```python
from math import factorial, prod
from time import monotonic

def partitions(n, cap, slots):
    if n == 0:
        yield ()
    elif slots:
        for h in range(min(n, cap), (n + slots - 1) // slots - 1, -1):
            for tail in partitions(n - h, h, slots - 1):
                yield (h,) + tail

def columns(lam, r):
    return tuple(i + h for i, h in enumerate(reversed(lam + (0,) * (r - len(lam)))))

def moments(N, x, b):
    return [1] + [x * prod(x + h + (n - h) * b for h in range(1, n))
                  for n in range(1, N + 1)]

def bareiss(A):
    A = [row[:] for row in A]
    prev = 1
    for i in range(len(A) - 1):
        p = A[i][i]
        assert p != 0
        for u in range(i + 1, len(A)):
            for v in range(i + 1, len(A)):
                A[u][v] = (p * A[u][v] - A[u][i] * A[i][v]) // prev
        prev = p
    return A[-1][-1]

def interpolate(values):
    row = list(values)
    newton = []
    fact = 1
    for j in range(len(values)):
        q, rem = divmod(row[0], fact)
        assert rem == 0
        newton.append(q)
        row = [v - u for u, v in zip(row, row[1:])]
        fact *= j + 1
    c = [newton[-1]]
    for j in range(len(newton) - 2, -1, -1):
        c = ([newton[j] - j * c[0]]
             + [u - j * v for u, v in zip(c, c[1:])] + [c[-1]])
    return c

def scan(r, targets):
    start = monotonic()
    D = r * (r - 1) // 2
    targets = sorted(set(targets))
    Smax = D + max(map(sum, targets))
    N = r - 1 + max(J[-1] for J in targets)

    # Every signed coefficient has absolute value <= r! (N+1)^Smax:
    # each unsigned Leibniz term is bounded by its value at (1,1,1).
    w = (factorial(r) * (N + 1)**Smax).bit_length() + 1
    B = 1 << w
    mask = B - 1

    # Share all subdeterminants from expansion along the last row.
    levels = [None] * (r + 1)
    levels[r] = targets
    plans = [None] * (r + 1)
    for k in range(r, 0, -1):
        children = [[J[:j] + J[j+1:] for j in range(k)] for J in levels[k]]
        levels[k-1] = sorted({C for cs in children for C in cs})
        idx = {C: i for i, C in enumerate(levels[k-1])}
        plans[k] = [
            [(idx[C], n if (k - 1 - j) % 2 == 0 else -1 - n)
             for j, C in enumerate(cs) for n in [k - 1 + J[j]]]
            for J, cs in zip(levels[k], children)
        ]

    grid = []
    for x in range(Smax + 1):
        p = moments(N, x, B)
        signed = p + [-v for v in reversed(p)]
        v = [1]
        for plan in plans[1:]:
            v = [sum(v[i] * signed[n] for i, n in terms) for terms in plan]
        grid.append(v)

    check = moments(N, 2, 3)
    pos = zero = interior_pos = support_exceptions = 0
    sampleJ = columns((7, 3, 2), r)
    sample = None
    for J, values in zip(targets, zip(*grid)):
        S = D + sum(J)
        packed = interpolate(values[:S+1])
        evaluation = 0
        for k, z in enumerate(packed):
            layer = []
            for j in range(S - k + 1):
                c = z & mask
                if c >= B // 2:
                    c -= B
                z = (z - c) >> w
                if c < 0:
                    print("NEGATIVE", "r", r, "I", tuple(range(r)), "J", J,
                          "(x,a,b)", (k, S-k-j, j), "coefficient", c, flush=True)
                    return False
                layer.append(c)
                pos += c > 0
                zero += c == 0
                interior_pos += c > 0 and min(j, S-k-j) >= 3
            assert z == 0 and layer == layer[::-1]
            expected_dense = r - int(J[0] == 0) <= k <= sum(J)
            support_exceptions += sum((c > 0) != expected_dense for c in layer)
            evaluation += (1 << k) * sum(c * 3**j for j, c in enumerate(layer))
            if J == sampleJ and k == (r - int(J[0] == 0) + sum(J)) // 2:
                j = (S-k) // 2
                sample = (J, (k, S-k-j, j), layer[j])
        assert evaluation == bareiss([[check[i+j] for j in J] for i in range(r)])
    print("r", r, "minors", len(targets), "positive", pos, "zero", zero,
          "positive_with_a,b>=3", interior_pos, "support_exceptions", support_exceptions,
          "sample(J,(x,a,b),c)", sample, "seconds", round(monotonic()-start, 2), flush=True)
    return True

for r in range(3, 8):
    targets = [columns(lam, r) for d in range(13) for lam in partitions(d, d, r)]
    if not scan(r, targets):
        break
```
