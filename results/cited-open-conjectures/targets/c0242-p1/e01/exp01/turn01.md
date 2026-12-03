```python
from collections import defaultdict
from fractions import Fraction
from math import comb

def search(t):
    n = 4*t*t
    N = n - 3
    k = n//2 - t
    ell = n - k
    x = k - 3
    parent = list(range(n + 1))

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for h in (0, 1):
        for i in range((N + 1)//2):
            if not x <= i <= x + 3:
                parent[root(h+i)] = root(h+N-i)

    roots = [root(a) for a in range(n + 1)]
    ids = {r: j for j, r in enumerate(dict.fromkeys(roots))}
    comp = [ids[r] for r in roots]  # ordered by least weight
    d = len(ids)
    rows = [[0]*d for _ in range(4)]
    c = 1
    for i in range(N + 1):
        for h, row in enumerate(rows):
            row[comp[h+i]] += c
        c = (-c * (N-i)) // (i+1)
    assert all(sum(row) == 0 for row in rows)

    def evaluate(mask):
        selected = [j for j in range(d) if (mask >> j) & 1]
        return tuple(sum(row[j] for j in selected) for row in rows)

    pairs = [[(comp[h+i], comp[h+N-i]) for i in range(x, x+4)]
             for h in (0, 1)]
    prefix = [0]*4
    active = [0]*4
    missing = [0]*4
    for mask in range(1 << d):
        s = evaluate(mask)
        for h in range(4):
            if s[h] != 0:
                break
            prefix[h] += 1
        if s[:2] == (0, 0):
            flags = [any(((mask >> a) ^ (mask >> b)) & 1 for a, b in p)
                     for p in pairs]
            active[flags[0] + 2*flags[1]] += 1
        if s.count(0) == 3:
            missing[next(h for h in range(4) if s[h])] += 1
        if not any(s) and mask not in (0, (1 << d)-1):
            print("COUNTEREXAMPLE:", "t =", t, "component minima =",
                  [comp.index(j) for j in range(d)], "bits =",
                  [(mask >> j) & 1 for j in range(d)], "S =", s)

    support = sorted([k-1, k, ell-1, ell])
    g = sum(1 << j for j in {comp[w] for w in support})
    assert [w for w in range(n+1) if (g >> comp[w]) & 1] == support
    direct = tuple(sum((-1)**((w-h) % 2) * comb(N, w-h) for w in support)
                   for h in range(4))
    assert direct == evaluate(g)
    ratio = Fraction(direct[3], comb(n, k))
    normalized = (-1)**((k-3) % 2) * (k+1) * (ell+1) * ratio
    if t == 46:
        print("Witness: t, n, support =", t, n, support)
        print("Component minima =", [comp.index(j) for j in range(d)])
        print("Component bits =", [(g >> j) & 1 for j in range(d)])
        print("S[:3] =", direct[:3], "; S3 / binom(n,k) =", ratio)
    return (d, tuple(prefix), tuple(active), tuple(missing), direct[:3], normalized)

groups = defaultdict(list)
for t in range(46, 65):
    groups[search(t)].append(t)

for (d, prefix, active, missing, first3, normalized), ts in groups.items():
    print("t =", ts, "; assignments per t =", 1 << d)
    print("Successive prefix-zero counts (including constants):", prefix)
    print("Among S0=S1=0, exceptional mismatches in neither/0 only/1 only/both:", active)
    print("Exactly three zeros, grouped by the nonzero window 0/1/2/3:", missing)
    print("Four-weight witness: S[:3] =", first3,
          "; (-1)^(k-3)*(k+1)*(ell+1)*S3/binom(n,k) =", normalized)
```
