```python
from collections import Counter, defaultdict
from functools import cache

# Vertex 0 is u, 1 is v, 2 is w, and 3,4 are the two leaves at v.
def tree(r, t, s, L=0):
    parent = [-1, 0, 1, 1, 1]
    for start, length in [(0, r), (2, t), (2, s), (0, L)]:
        x = start
        for _ in range(length):
            parent.append(x)
            x = len(parent) - 1
    return parent

# Base-64 digits are part multiplicities; none exceeds 45.
def unit(j):
    return 1 << (6 * (j - 1))

def core_profiles(parent):
    m = len(parent)
    profiles = {}
    for mask in range(1 << (m - 1)):
        sizes = [1] * m
        mu = 0
        for j in range(m - 1, 0, -1):
            if mask & (1 << (j - 1)):
                mu += unit(sizes[j])
            else:
                sizes[parent[j]] += sizes[j]
        profiles.setdefault((sizes[0], mu), mask)
    return profiles

# Direct Theorem 4.1 calculation. Closed even blocks contribute -2;
# a closed odd block of size h >= 3 contributes h*z, with z^2=0.
# The open root block is indexed by its size and is not yet weighted.
def coefficient(parent):
    states = [{1: (1, 0)} for _ in parent]
    for j in range(len(parent) - 1, 0, -1):
        p = parent[j]
        merged = defaultdict(lambda: [0, 0])
        for i, (a, b) in states[p].items():
            for h, (c, e) in states[j].items():
                A, B = a*c, a*e + b*c
                kept = merged[i+h]
                kept[0] += A
                kept[1] += B
                if h % 2 == 0:
                    merged[i][0] -= 2*A
                    merged[i][1] -= 2*B
                elif h >= 3:
                    merged[i][1] += h*A
        states[p] = merged
    odd_root = sum(h*a for h, (a, b) in states[0].items() if h % 2 and h >= 3)
    even_root = sum(-2*b for h, (a, b) in states[0].items() if h % 2 == 0)
    k = (len(parent) - 3) // 2
    return (-1)**k * (odd_root + even_root), (odd_root, even_root)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

r, t, s = 3, 2, 7
parent = tree(r, t, s)
m = len(parent)
profiles = core_profiles(parent)
by_mask = {mask: profile for profile, mask in profiles.items()}
print("core vertices, masks, distinct profiles:", m, 1 << (m-1), len(profiles))

# W[L][type] stores (core cut mask, final size q of u's block).
# Either all L vertices join u's block, or the terminal path block
# has some size j and deleting it gives a witness in W[L-j].
W = []
for L in range(46 - m):
    w = {mu + unit(d+L): (mask, d+L) for (d, mu), mask in profiles.items()}
    for j in range(1, L+1):
        bit = unit(j)
        for typ, witness in W[L-j].items():
            w.setdefault(typ + bit, witness)
    W.append(w)
    if not L or L % 2:
        continue
    n = m + L
    coeff, root_sums = coefficient(tree(r, t, s, L))
    assert coeff == 2*(L+t-r-s)-1
    missing = 0
    first = None
    checked = 0
    for parts in partitions(n):
        typ = sum(map(unit, parts))
        if typ not in w:
            missing += 1
            if first is None and parts[0] >= 2:
                first = parts
            continue
        checked += 1
        if L == 20:
            mask, q = w[typ]
            d, mu = by_mask[mask]
            assert d <= q <= d+L
            need = mu + unit(q)
            assert all((need >> shift) % 64 <= (typ >> shift) % 64
                       for shift in range(0, need.bit_length(), 6))
    assert checked == len(w)
    print(f"L={L:2} n={n}: coefficient={coeff:+d}, "
          f"types={checked}/{checked+missing}, missing={missing}, "
          f"first_missing_without_ones={first}", flush=True)
    if L == 20:
        print("seed Theorem 4.1 subtotals before global sign "
              "(odd u-block, even u-block):", root_sums, flush=True)
```
