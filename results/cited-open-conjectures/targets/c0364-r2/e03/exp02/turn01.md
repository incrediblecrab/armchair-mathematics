```python
from collections import Counter
from math import comb

def row_options(used, target, width, rows_left):
    slots = []
    for k, u in enumerate(used):
        # A future row can raise the count of k+1 only to the old count of k.
        lo = max(0, target[k + rows_left] - u) if k + rows_left < len(target) else 0
        hi = min(width, target[k] - u, used[k - 1] - u if k else width)
        if lo > hi:
            return
        if hi:
            slots.append((k, lo, hi))
    low = [0] * (len(slots) + 1)
    high = low.copy()
    for i in reversed(range(len(slots))):
        low[i] = low[i + 1] + slots[i][1]
        high[i] = high[i + 1] + slots[i][2]

    def fill(i, left, row):
        if i == len(slots):
            if left == 0:
                yield row
            return
        k, lo, hi = slots[i]
        for x in range(max(lo, left - high[i + 1]), min(hi, left - low[i + 1]) + 1):
            yield from fill(i + 1, left - x, row + (k,) * x)

    yield from fill(0, width, ())

def lr(lam, mu, nu, M, mark=()):
    # Letters are zero-based. Count semistandard skew tableaux with ballot reading word.
    n = len(nu)
    target = tuple(M * x for x in mu)
    overlap = [0] + [M * max(0, nu[i] - lam[i - 1]) for i in range(1, n)] + [0]
    states = Counter({((0,) * len(mu), (), ()): 1})
    for i in range(n):
        width = M * (nu[i] - lam[i])
        nxt = Counter()
        for (used, above, signature), count in states.items():
            for row in row_options(used, target, width, n - i - 1):
                h = overlap[i]
                if any(row[width - h + p] <= above[p] for p in range(h)):
                    continue
                new = list(used)
                for k in row:
                    new[k] += 1
                sig = signature + (width - row.count(0),) if i in mark else signature
                nxt[tuple(new), row[:overlap[i + 1]], sig] += count
        states = nxt
    out = Counter()
    for (used, _, sig), count in states.items():
        assert used == target
        out[sig] += count
    return out

def blocks(r, t, j):
    lam = tuple(v for v in reversed(range(r)) for _ in range(t))
    return lam, (r - j,) + (1,) * (r*t - r + j), tuple(x + 1 for x in lam)

def ribbon(widths, joined, j):
    # joined contains zero-based lower row indices with a one-cell overlap.
    n = len(widths)
    lam, nu = [0] * n, [0] * n
    for i in reversed(range(n)):
        if i + 1 < n:
            lam[i] = nu[i + 1] - int(i + 1 in joined)
        nu[i] = lam[i] + widths[i]
    b = len(joined) + j
    return tuple(lam), (sum(widths) - b,) + (1,) * b, tuple(nu)

for r in (4, 5):
    for j in (1, r - 2):
        for t in (1, 2, 3, 6):
            triple = blocks(r, t, j)
            counts = [lr(*triple, M).total() for M in range(1, 6)]
            print("blocks", (r, t, j), "L(1..5)", counts,
                  "matches", counts == [comb(M + r - 2, r - 2) for M in range(1, 6)],
                  flush=True)

for j in (1, 2):
    triple = blocks(4, 3, j)
    fibers = lr(*triple, 3, mark=(3, 6, 9))
    print("rank 12, M=3, j=", j, "optional non-1 counts : number of tableaux",
          sorted(fibers.items()), flush=True)

for widths, joined in [
    ((3, 1, 2, 4, 2, 1, 3), {1, 3, 6}),
    ((1, 3, 2, 1, 4, 2, 1, 2), {1, 2, 5, 6}),
    ((2, 3, 1, 2, 1, 3, 1, 2), {2, 4, 7}),
]:
    r = len(widths) - len(joined)
    for j in (1, r - 2):
        triple = ribbon(widths, joined, j)
        counts = [lr(*triple, M).total() for M in range(1, 5)]
        print("unequal ribbon (lambda,mu,nu)", triple, "L(1..4)", counts,
              "matches", counts == [comb(M + r - 2, r - 2) for M in range(1, 5)],
              flush=True)
```
