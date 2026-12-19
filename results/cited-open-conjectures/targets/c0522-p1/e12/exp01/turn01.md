```python
from itertools import combinations

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i,) + tail

def profiles(c, t):
    for sizes in partitions(12 - t):
        if sum(s % 2 for s in sizes) != t + 2:
            continue
        seen = set()
        for i, j in combinations(range(len(sizes)), 2):
            a, b = sizes[i], sizes[j]
            rest = tuple(s for h, s in enumerate(sizes) if h not in (i, j))
            key = (a, b, rest)
            if a % 2 and b % 2 and sum(rest) <= c and key not in seen:
                seen.add(key)
                yield key

def test(c, t, a, b, rest):
    # Representatives: x=0, y=a. Only xy is missing from the forced
    # cross-component H-edges. Internal H-edges can only consume slots.
    comp = [i for i, s in enumerate((a, b) + rest) for _ in range(s)]
    L = range(len(comp))
    N = [{v for v in L if comp[u] != comp[v] and {u, v} != {0, a}}
         for u in L]
    cap = [9 - len(ns) for ns in N]
    C, O = sum(cap), 12 + t
    if min(cap) < 0:
        return "degree", C
    assert C == 2 + sum(s * (s + t - 3) for s in (a, b) + rest)
    for u in L:
        # The inequality is easiest to meet at the largest possible b_u.
        d = cap[u]
        if c * (O - d) > C + 7 * d:
            return f"two-walk u={u}: {c*(O-d)}>{C+7*d}", C
    for u in L:
        if cap[u] == 0:
            limit = sum(cap[v] for v in N[u])
            if O * c > limit:
                return f"saturated u={u}: {O*c}>{limit}", C
    return "survives", C

for c in (3, 4):
    survivors = []
    for t in range(c + 1):
        rows = []
        for a, b, rest in profiles(c, t):
            reason, C = test(c, t, a, b, rest)
            if reason == "survives":
                survivors.append((t, a, b, rest, C))
            if reason != "degree":
                rows.append(((a, b, rest), C, reason))
        print(f"c={c} t={t} degree-feasible rooted profiles:", rows)
    print(f"c={c} survivors (including empty barriers):", survivors)
```
