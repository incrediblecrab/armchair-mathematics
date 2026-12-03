```python
from collections import Counter, deque
from itertools import combinations

seed = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
heavy = [(r,c) for r in range(7,14) for c in range(7) if seed[r] >> c & 1]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def path(a, s, t):
    pred = {s: None}
    q = deque([s])
    while q and t not in pred:
        u = q.popleft()
        for v in bits(a[u]):
            if v not in pred:
                pred[v] = u
                q.append(v)
    if t not in pred:
        return None
    p = []
    while t is not None:
        p.append(t)
        t = pred[t]
    return p[::-1]

def detours(rows, r, c):
    n = len(rows)
    g = list(rows)
    assert g[r] & (1 << c)
    g[r] ^= 1 << c
    a = [1 << (i+n) for i in range(n)] + [
        (m & ~(1 << r)) if i != c else 0 for i,m in enumerate(g)
    ]
    orig = a.copy()
    flow = 0
    while (p := path(a, r+n, c)) is not None:
        for i,j in zip(p,p[1:]):
            assert a[i] >> j & 1 and not (a[j] >> i & 1)
            a[i] ^= 1 << j
            a[j] |= 1 << i
        flow += 1
    # In the quotient n=14: !a[i] is NOT the split-arc saturation test.
    sat = {i for i in range(n) if not (a[i] & (1 << (i+n)))}
    old = {i for i in range(n) if not a[i]}
    used = [orig[i+n] & ~a[i+n] for i in range(n)]
    paths = []
    interior = set()
    for _ in range(flow):
        p = path(used, r, c)
        assert p and len(p) >= 3
        assert set(p[1:-1]) <= sat and interior.isdisjoint(p[1:-1])
        interior.update(p[1:-1])
        for i,j in zip(p,p[1:]):
            assert g[i] & (1 << j)
            used[i] ^= 1 << j
        paths.append(p)
    assert old <= sat
    sep = None
    if flow <= 3:
        for S in combinations(sorted(sat-{r,c}), flow):
            live = (1 << n)-1-sum(1 << i for i in S)
            if path([m & live for m in g], r, c) is None:
                sep = S
                break
        assert sep is not None
    return paths, sep, sat, old, a

base_hist = Counter()
base_example = None
for r,c in heavy:
    paths,sep,sat,old,a = detours(seed,r,c)
    base_hist[len(paths)] += 1
    if sep and not set(sep) <= old and base_example is None:
        i = next(i for i in sep if i not in old)
        base_example = (r,c,paths,sep,i,sorted(bits(a[i])),i+14)
print("14-vertex control, detour count -> heavy arcs:", sorted(base_hist.items()))
print("Corrected saturation regression (r,c,disjoint detours,minimum separator,"
      "missed split vertex,residual neighbors of its input,split output):", base_example)

# Replay the strongest representative with a method using neither residual
# bipartite matching nor the per-sheet cut-cube calculation.
rows = []
for sh in range(2):
    for i,m in enumerate(seed):
        if sh == 0 and i in (0,1):
            m ^= (1<<2)|(1<<3)
        if sh == 1 and i in (7,8):
            m ^= (1<<12)|(1<<10)
        out = 0
        for j in bits(m):
            sbit = (102 >> heavy.index((i,j))) & 1 if (i,j) in heavy else 0
            out |= 1 << (j+14*(sh^sbit))
        rows.append(out)
hist = Counter()
critical = []
first_detours = None
for r in range(28):
    for c in bits(rows[r]):
        if not (r%14 >= 7 and c%14 < 7):
            continue
        paths,S,*_ = detours(rows,r,c)
        hist[len(paths)] += 1
        if S is not None:
            critical.append((r,c,S))
        elif first_detours is None:
            first_detours = (r,c,paths[:4])
assert sum(hist.values()) == 26 and len(critical) == 8
print("Strong maximum representative, detour count -> heavy arcs:", sorted(hist.items()))
print("Critical heavy arcs and one minimum separator each:",critical)
print("Dispensable heavy arc, four internally disjoint detours:", first_detours)
```

