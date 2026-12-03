```python
from collections import Counter
import numpy as np

D = 26
A = list(range(-2, 7))
X = [(a+1, a, a-1, 10-3*a) for a in A]

def simple(u, s):
    a, b, c, d = u
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))[s]

def length(u):
    return sum(abs((u[j]-u[i])//4) for j in range(4) for i in range(j))

def maximal(u):
    return u[0] > u[1] > u[2]

# BFS records one reduced word implicitly as a parent and a last letter.
W = [(1, 2, 3, 4)]
idx = {W[0]: 0}
L, parent, last, step = [0], [-1], [-1], []
for i, u in enumerate(W):
    if L[i] == D:
        break
    row = []
    for s in range(4):
        v = simple(u, s)
        if v not in idx:
            idx[v] = len(W)
            W.append(v)
            L.append(L[i]+1)
            parent.append(i)
            last.append(s)
        row.append(idx[v])
    step.append(row)

N = len(W)
assert all(length(u) == l for u, l in zip(W, L))
xi = [idx[x] for x in X]
assert all(maximal(X[j]) and L[i] == 3+3*abs(A[j]-2) for j, i in enumerate(xi))

down, ideal = [[]], [1]
own = {i: 1 << j for j, i in enumerate(xi)}
bottoms = [own.get(0, 0)]
up_x = [[] for _ in A]
where_x = {i: j for j, i in enumerate(xi)}
low, high = [], []
for i in range(1, N):
    p, s = parent[i], last[i]
    # Delete the last letter, or delete earlier in p and retain the last letter.
    ds = [p] + [step[v][s] for v in down[p]]
    assert len(set(ds)) == L[i] and all(L[v] < L[i] for v in ds)
    down.append(ds)
    low.extend(ds)
    high.extend([i]*len(ds))
    I, B = 1 << i, own.get(i, 0)
    for v in ds:
        if L[v]+1 == L[i]:
            I |= ideal[v]
            B |= bottoms[v]
        if v in where_x:
            up_x[where_x[v]].append(i)
    ideal.append(I)
    bottoms.append(B)

low, high = np.array(low, dtype=np.int32), np.array(high, dtype=np.int32)
lens = np.array(L, dtype=np.int32)
bottoms = np.array(bottoms, dtype=np.uint16)
blocked = []
for j, x in enumerate(X):
    bs = {}
    for y in up_x[j]:
        v = W[y]
        if v[0] == x[0] and v[2] == x[2]:
            k, rem = divmod(v[1]-x[3], 4)
            assert rem == 0 and v[3] == x[1]-4*k and not maximal(v)
            bs[y] = k
    blocked.append(bs)

stats = [Counter() for _ in A]
det_hist, all_hist = Counter(), Counter()
best = {}
tops = [i for i, u in enumerate(W) if maximal(u)]

def keep(name, score, record):
    if name not in best or score < best[name][0]:
        best[name] = score, record

for w in tops:
    m = L[w]
    inside = np.unpackbits(np.frombuffer(
        ideal[w].to_bytes((N+7)//8, "little"), dtype=np.uint8),
        bitorder="little", count=N).view(np.bool_)
    # Every edge from an upper endpoint in this ideal stays in the ideal.
    deg = lens + np.bincount(low[inside[high]], minlength=N)
    assert np.all(deg[inside] >= m)
    pos = inside & (deg > m)
    # Independent witness test: a positive vertex dominates exactly the
    # marked bottoms propagated to it along covers.
    witness_mask = int(np.bitwise_or.reduce(bottoms[pos], initial=np.uint16(0)))
    for j, x in enumerate(xi):
        if not inside[x]:
            continue
        st = stats[j]
        st["comparable"] += 1
        nb = [y for y in up_x[j] if inside[y]]
        assert len(nb) == int(deg[x])-L[x]
        bs = [y for y in nb if y in blocked[j] and pos[y]]
        if bs:
            st["positive_string_any_bottom"] += 1
        if deg[x] != m:
            if bs:
                y = bs[0]
                keep("positive_string_positive_bottom", (int(deg[x])-m,m,A[j],W[w]),
                     (A[j], W[x], W[w], m, int(deg[x]), blocked[j][y], W[y], int(deg[y])))
            continue
        st["zero"] += 1
        if not (witness_mask & (1 << j)):
            assert not bs
            continue
        st["zero_positive_above"] += 1
        elig = [y for y in nb if maximal(W[y])]
        det = [y for y in elig if pos[y]]
        all_hist[len(det)] += 1
        if bs:
            st["zero_positive_string"] += 1
            st["positive_k_incidences_at_zero"] += len(bs)
            det_hist[len(det)] += 1
        if not det:
            st["undetected_any_witness"] += 1
        if bs or not det or "other_witness" not in best:
            y = bs[0] if bs else int(np.flatnonzero(pos & ((bottoms & (1 << j)) != 0))[0])
            rec = dict(a=A[j], x=W[x], w=W[w], top_length=m, bottom_degree=int(deg[x]),
                       all_up_count=len(nb), witness=W[y], witness_length=L[y],
                       witness_degree=int(deg[y]), k=blocked[j].get(y),
                       eligible=[(W[v],L[v],int(deg[v])) for v in elig])
            key = (len(det),m,len(elig),A[j],W[w])
            if bs:
                keep("blocked_witness", key, rec)
            if not det:
                keep("undetected", key, rec)
            if not bs:
                keep("other_witness", key, rec)

print("ball, maximal tops, downward reflection edges:", N, len(tops), len(low))
print("a comparable zero zero_positive_above positive_string_any_bottom "
      "zero_positive_string positive_k_incidences_at_zero undetected_any_witness")
cols = ("comparable","zero","zero_positive_above","positive_string_any_bottom",
        "zero_positive_string","positive_k_incidences_at_zero","undetected_any_witness")
for a, st in zip(A, stats):
    print(a, *(st[c] for c in cols))
print("total", *(sum(st[c] for st in stats) for c in cols))
print("positive maximal neighbor histogram, zero bottom with positive string:", sorted(det_hist.items()))
print("positive maximal neighbor histogram, zero bottom with any witness:", sorted(all_hist.items()))
for name, (_, rec) in best.items():
    print(name, rec)
```
