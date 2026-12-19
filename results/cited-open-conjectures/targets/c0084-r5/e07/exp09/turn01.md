```python
from collections import Counter, defaultdict
import numpy as np

# (a,b,c) represents (a,b,c,7-c,7-b,7-a).
E = (1, 2, 3)
def steps(x):
    a, b, c = x
    return ((1-a, b, c), (b, a, c), (a, c, b), (a, b, 7-c))

def top(m, k):
    return (1+6*m, 2+6*k, 3-6*m)

def descent_length(x):
    h = 0
    while x != E:
        a, b, c = x
        desc = (a <= 0, a > b, b > c, c >= 4)
        assert any(desc)
        x = steps(x)[desc.index(True)]
        h += 1
    return h

params = [(4, 0)] + [(m, 0) for m in range(1, 7) if m != 4]
params += [(m, k) for m in range(2, 6) for k in range(1-m, m) if k]
L = max(descent_length(top(*p)) for p in params)

# BFS supplies intrinsic folded lengths and one reduced word per element.
V, ix, starts = [E], {E: 0}, [0, 1]
parent, last, moves = [-1], [-1], []
for h in range(L):
    for i in range(starts[h], starts[h+1]):
        row = []
        for s, z in enumerate(steps(V[i])):
            j = ix.get(z)
            if j is None:
                j = ix[z] = len(V)
                V.append(z)
                parent.append(i)
                last.append(s)
            row.append(j)
        moves.append(row)
    starts.append(len(V))

move = np.asarray(moves, dtype=np.int32)
del moves
parent = np.asarray(parent, dtype=np.int32)
last = np.asarray(last, dtype=np.int8)
length = np.repeat(np.arange(L+1, dtype=np.int16), np.diff(starts))
lens = length.tolist()
eligible = [a > b > c for a, b, c in V]

# If y=p*s, the one-letter deletions are p and (each deletion of p)*s.
# No reduction or cover test is applied to those products here.
cuts = np.empty((len(V), L), dtype=np.int32)
for h in range(1, L+1):
    lo, hi = starts[h:h+2]
    for s in range(4):
        ids = np.flatnonzero(last[lo:hi] == s) + lo
        p = parent[ids]
        cuts[ids, 0] = p
        if h > 1:
            cuts[ids, 1:h] = move[cuts[p, :h-1], s]
    block = cuts[lo:hi, :h]
    assert np.all(length[block] < h)
    if h > 1:
        assert np.all(np.diff(np.sort(block, axis=1), axis=1) > 0)

print("folded ball:", L, len(V), "parameter count:", len(params), flush=True)
total, survivors, decisive_depth = Counter(), Counter(), Counter()
best_key, best_cert = None, None

for m, k in params:
    w = ix[top(m, k)]
    H = lens[w]
    assert eligible[w] and H == descent_length(V[w]) and (k or H == 10*m)
    active = np.array([w], dtype=np.int32)
    up = defaultdict(list)
    q, witness = {}, {}
    stats, hist = Counter(), Counter()
    bottom = max(0, H-8)
    for h in range(H, bottom-1, -1):
        depth = H-h
        for x in active.tolist():
            us = up[x]
            q[x] = len(us) - depth
            assert q[x] >= 0
            # Propagate witnesses only by covers, with NO eligibility filter.
            witness[x] = x if q[x] else next(
                (witness[y] for y in us if lens[y] == h+1 and witness[y] is not None), None)
            stats["band"] += 1
            if not eligible[x]:
                continue
            stats["max"] += 1
            if q[x]:
                continue
            stats["zero"] += 1
            if witness[x] is None:
                continue
            stats["decisive"] += 1
            pos = [y for y in us if q[y] > 0]
            kept = [y for y in pos if eligible[y]]
            n = len(kept)
            hist[n] += 1
            decisive_depth[depth] += 1
            key = (n, -(len(pos)-n), depth)
            if best_key is None or key < best_key:
                best_key = key
                chain = [x]
                while not q[chain[-1]]:
                    z = chain[-1]
                    chain.append(next(y for y in up[z] if lens[y] == lens[z]+1
                                      and witness[y] == witness[z]))
                best_cert = dict(
                    m=m, k=k, w=V[w], length_w=H, x=V[x], length_x=h,
                    degree_x=h+len(us),
                    witness_cover_chain=[(V[z], lens[z], H+q[z]) for z in chain],
                    all_up=sorted((V[y], lens[y], H+q[y], eligible[y]) for y in us))
        if h > bottom:
            rows = cuts[active, :h]
            heights = length[rows]
            ii, jj = np.nonzero(heights >= bottom)
            for x, y in zip(rows[ii, jj].tolist(), active[ii].tolist()):
                up[x].append(y)
            active = np.unique(rows[heights == h-1])
    total.update(stats)
    survivors.update(hist)
    print((m,k), "L", H, "band/max/zero/decisive",
          tuple(stats[c] for c in ("band","max","zero","decisive")),
          "positive eligible counts", sorted(hist.items()), flush=True)
    if (m,k) == (4,0):
        print("pilot certificate:", best_cert, flush=True)

print("TOTAL", dict(total), "survivor histogram", sorted(survivors.items()),
      "decisive by depth", sorted(decisive_depth.items()))
print("fewest survivors, then most positive rejections:", best_cert)
```
