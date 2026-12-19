```python
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

# Marks are 0 and 1. In a common cycle, a and b are the two directed
# distances between marks; otherwise they are the two marked cycle lengths.
def representative(n, key):
    common, a, b, rest = key
    A = [0, *range(2, a + 1)]
    B = [1, *range(a + 1, a + b)]
    cycles = [A + B] if common else [A, B]
    k = a + b
    for length in rest:
        cycles.append(list(range(k, k + length)))
        k += length
    p = list(range(n))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i] = j
    return p

def run(n):
    index, odd = {}, []
    ncols = 0
    mass = [0, 0]
    for m in range(n - 1):
        for rest in partitions(m):
            counts = Counter(rest)
            split = all(k % 2 and v == 1 for k, v in counts.items())
            z = prod(k**v * factorial(v) for k, v in counts.items())
            orbit_size = factorial(n - 2) // z   # before splitting
            assert not split or orbit_size % 2 == 0
            for a in range(1, n - m):
                b = n - m - a
                for common in (0, 1):
                    key = (common, a, b, rest)
                    parity = (n - (len(rest) + 2 - common)) % 2
                    mass[parity] += orbit_size
                    if parity:
                        odd.append((key, split))
                    else:
                        index[key] = (ncols, split)
                        ncols += 1 + split
    assert mass == [factorial(n) // 2] * 2

    def column(p):
        seen = bytearray(n)
        order = []
        u = p[0]
        while u >= 2:
            seen[u] = 1
            order.append(u)
            u = p[u]
        common, a = u, len(order) + 1
        u = p[1]
        while u >= 2:
            seen[u] = 1
            order.append(u)
            u = p[u]
        b = len(order) + 2 - a
        rest = []
        for u in range(2, n):
            if not seen[u]:
                c = []
                while not seen[u]:
                    seen[u] = 1
                    c.append(u)
                    u = p[u]
                rest.append(c)
        rest.sort(key=len)
        j, split = index[common, a, b, tuple(map(len, rest))]
        if split:
            # Sign of the relabeling from the canonical representative.
            # Rotating any unmarked cycle leaves this sign unchanged.
            for c in rest:
                order.extend(c)
            mask = sign = 0
            for u in order:
                sign ^= (mask >> u).bit_count() & 1
                mask |= 1 << u
            j += sign
        return j

    pairs = list(combinations(range(n), 2))
    swap = list(range(n))
    swap[2], swap[3] = 3, 2
    forbidden, units = set(), []
    row_A = (0, 1, 1, (1,) * (n - 8) + (2,) * 3)
    row_B = (1, 1, 1, (1,) * (n - 6) + (2,) * 2)
    target = (1, 1, 1, row_A[3])
    target_col, target_split = index[target]
    assert not target_split
    core = {}

    for key, split in odd:
        p = representative(n, key)
        for sheet in range(1 + split):
            if sheet:
                p = [swap[p[swap[i]]] for i in range(n)]
            row = Counter()
            for i, j in pairs:
                # For the right action, (i j)g swaps entries i,j of g.
                p[i], p[j] = p[j], p[i]
                row[column(p)] += 1
                p[i], p[j] = p[j], p[i]
            assert sum(row.values()) == comb(n, 2)
            units.append(tuple(j for j, v in row.items() if v == 1))
            forbidden.update(j for j, v in row.items() if v > 1)
            if key == row_A or key == row_B:
                core[key] = row

    empty = sum(all(j in forbidden for j in js) for js in units)
    assert len(units) == ncols  # right multiplication by (0 1) pairs the orbits
    assert [j for j, v in core[row_A].items() if v == 1] == [target_col]
    assert core[row_B][target_col] == comb(n - 6, 2) > 1
    assert empty > 0
    print(f"n={n}: {len(units)} odd rows, {ncols} even columns; "
          f"{len(forbidden)} forbidden columns, {empty} uncoverable rows")
    print("Two-row infeasibility certificate (cycle notation now 1-based):")
    print("  g=(3 4)(5 6)(7 8): nonzero coefficients",
          sorted(core[row_A].values()))
    print("  Sole unit column O is the orbit of (1 2)(3 4)(5 6)(7 8).")
    print("  g=(1 2)(3 4)(5 6): coefficient of O =", core[row_B][target_col],
          flush=True)

for n in (21, 25):
    run(n)
```
