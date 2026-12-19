```python
from collections import defaultdict
from functools import cache

@cache
def down(v):
    row = []
    for i in range(len(v)):
        l, r = i - 1, i + 1
        while l >= 0 and r < len(v) and v[l] == v[r]:
            l -= 1
            r += 1
        row.append(v[:l + 1] + v[r:])
    assert len(set(row)) == len(v)
    return tuple(row)

@cache
def maximum(v):
    return v if v.endswith("c") else v + "c"

def interval(w):
    words = {""}
    for s in w:
        words |= {v + s for v in words if not v.endswith(s)}
    return sorted(words, key=lambda v: (-len(v), v))

def examine(w):
    n = len(w)
    words = interval(w)
    degree = {v: len(v) for v in words}
    up = {v: [] for v in words if v.endswith("c")}
    for y in words:
        for x in down(y):
            degree[x] += 1
            if x in up:
                up[x].append((y, maximum(y)))

    # Independent test of "somewhere above": propagate positives down full
    # Bruhat covers, without normalizing or restricting the positive vertex.
    above = {v: degree[v] > n for v in words}
    for y in words:
        if above[y]:
            for x in down(y):
                if len(x) + 1 == len(y):
                    above[x] = True

    dist = {}
    inf = n + 1
    for x, row in up.items():  # decreasing length
        assert degree[x] == degree[x[:-1]] >= n
        assert len(row) == len({m for _, m in row})
        assert all(m in up and len(m) > len(x) for _, m in row)
        assert degree[x] == len(x) + len(row)
        best = min((dist[m] for _, m in row), default=inf)
        dist[x] = 0 if degree[x] > n else min(inf, best + 1)
        assert (dist[x] < inf) == above[x]

    positive = sum(d == 0 for d in dist.values())
    direct = sum(d == 1 for d in dist.values())
    delayed = sum(1 < d < inf for d in dist.values())
    norm_only = sum(dist[x] == 1 and
                    not any(y == m and degree[m] > n for y, m in row)
                    for x, row in up.items())
    stats = (1, len(up), positive, direct, norm_only, delayed, int(delayed > 0))
    if not delayed:
        return stats, None

    x = min((v for v in up if dist[v] == 2), key=lambda v: (len(v), v))
    y = min(m for _, m in up[x] if dist[m] == 1)
    z = min(m for _, m in up[y] if dist[m] == 0)
    cert = {
        "w": w, "x_y_z": (x, y, z), "full_interval_size": len(words),
        "x_up_raw_max_degree": sorted((u, m, degree[m]) for u, m in up[x]),
        "raw_endpoint_from_y_to_z": next(u for u, m in up[y] if m == z),
        "z_full_down": down(z), "z_full_up": sorted(u for u, _ in up[z]),
    }
    by_degree = defaultdict(list)
    for v in up:
        by_degree[degree[v]].append(v)
    cert["full_degree_table_by_maximum_same_degree_after_removing_final_c"] = {
        d: sorted(vs, key=lambda v: (len(v), v)) for d, vs in sorted(by_degree.items())
    }
    return stats, cert

swap = str.maketrans("ab", "ba")
tops = ["c"]
totals = [0] * 7
first = None
print("length tops maximal_pairs positive_pairs distance1_pairs "
      "distance1_requiring_normalization delayed_pairs delayed_tops")
for n in range(1, 13):
    counts = [0] * 7
    for w in sorted(tops):
        if w > w.translate(swap):
            continue
        stats, cert = examine(w)
        counts = [a + b for a, b in zip(counts, stats)]
        if first is None and cert is not None:
            first = cert
    assert counts[0] == (1 if n == 1 else 2**(n - 2))
    print(n, *counts, flush=True)
    totals = [a + b for a, b in zip(totals, counts)]
    tops = [s + v for v in tops for s in "abc" if s != v[0]]
print("TOTAL", *totals)
print("FIRST CERTIFICATE", first)
```
