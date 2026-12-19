```python
from itertools import combinations, pairwise
from math import comb

def colouring(k, q):
    n = (k - 1) * q + 1
    blue = [bytearray(n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(i + 1, min(n + 1, i + q)):
            blue[i][j] = blue[j][i] = 1
    for i, j in [(1, q+1), (1, n-1), (2, n-1), (2, n)]:
        blue[i][j] = blue[j][i] = 1
    for i, j in [(2, q), (2, q+1), (n-q, n-1), (n-q+1, n-1)]:
        blue[i][j] = blue[j][i] = 0
    return n, blue

def red_path_counts(n, blue, k):
    succ = [[] for _ in range(n + 1)]
    height = [1] * (n + 1)
    for i in range(n, 0, -1):
        succ[i] = [j for j in range(i + 1, n + 1) if not blue[i][j]]
        height[i] = 1 + max((height[j] for j in succ[i]), default=0)
    endpoints = {}
    for s in range(1, n + 1):
        if height[s] < k:
            continue
        ways = {s: 1}
        for t in range(1, k):
            new = {}
            for i, count in ways.items():
                for j in succ[i]:
                    if height[j] >= k - t:
                        new[j] = new.get(j, 0) + count
            ways = new
        endpoints.update({(s, j): count for j, count in ways.items()})
    cycles = sum(c for (s, j), c in endpoints.items() if not blue[s][j])
    return cycles, endpoints

def blue_longest(n, blue):
    # For [i,j], skip the opposite endpoint, or use ij and switch sides.
    # These choices are disjoint, so ties add their multiplicities.
    right_len = [1] * (n + 1)
    right_num = [1] * (n + 1)
    best = total = 0
    for i in range(n, 0, -1):
        left, lc = 1, 1
        for j in range(i + 1, n + 1):
            if not blue[i][j]:
                continue
            a, ac = left, lc                 # left start on [i,j-1]
            b, bc = right_len[j], right_num[j]  # right start on [i+1,j]
            if b + 1 >= a:
                left, lc = b + 1, bc + (ac if b + 1 == a else 0)
            if a + 1 >= b:
                right_len[j] = a + 1
                right_num[j] = ac + (bc if a + 1 == b else 0)
        if left > best:
            best, total = left, lc
        elif left == best:
            total += lc
    return best, total

def direct(n, blue, k, q):
    vertices = range(1, n + 1)
    cycles = sum(not blue[v[0]][v[-1]] and
                 all(not blue[a][b] for a, b in pairwise(v))
                 for v in combinations(vertices, k))
    def ap(m):
        order = [t//2 if t % 2 == 0 else m-1-t//2 for t in range(m)]
        edges = list(pairwise(order))
        return sum(all(blue[v[a]][v[b]] for a, b in edges)
                   for v in combinations(vertices, m))
    return cycles, ap(q), ap(q + 1)

grid = [(k, q) for k in range(3, 25) for q in range(3, 25)]
extra = [(64, 3), (3, 64), (64, 4), (4, 64), (32, 32)]
audit = {(3, 3), (3, 4), (4, 3), (4, 4), (7, 4)}
bad = []
profile_matches = 0
for k, q in grid + extra:
    n, blue = colouring(k, q)
    cycles, endpoints = red_path_counts(n, blue, k)
    p, multiplicity = blue_longest(n, blue)
    if cycles or p != q:
        bad.append((k, q, n, cycles, p, endpoints))
    profile_matches += (endpoints == {
        (1, n-1): 1, (2, n-1): comb(k, 2), (2, n): k-1
    })
    if (k, q) in audit:
        c, aq, aq1 = direct(n, blue, k, q)
        print(f"subsets k={k} q={q} N={n}: MC_k={c}/{comb(n,k)}, "
              f"AP_q={aq}/{comb(n,q)}, AP_(q+1)={aq1}/{comb(n,q+1)}, "
              f"P={p}, red_path_endpoints={endpoints}", flush=True)
        assert c == cycles and (p != q or (aq == multiplicity and aq1 == 0))
    if (k, q) in extra:
        print(f"stress k={k} q={q} N={n}: red_MC={cycles}, "
              f"P={p}, longest_blue_copies={multiplicity}", flush=True)
print("parameter pairs:", len(grid + extra), "failures:", len(bad),
      "exact red endpoint profile matches:", profile_matches)
if bad:
    print("first failure:", bad[0])
```
