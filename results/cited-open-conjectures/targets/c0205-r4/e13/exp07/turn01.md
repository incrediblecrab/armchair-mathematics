```python
from itertools import combinations
from collections import Counter
import numpy as np
import tempfile

n = 16
V = range(n)
# Row order: two copies of each doubled start, then the twelve single starts.
lengths = []
for inds in combinations(V, 9):
    x = [int(i in inds) for i in V]
    if x[0] <= x[1] and x[2] <= x[3]:
        lengths.append(x)
L0 = np.array(lengths, dtype=np.int8)

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

seen_patterns = set()
degree_count = expansion_count = patterns = 0
hist = Counter()
best = 100
example = None
survivors = []
for doubles in combinations(V, 2):
    rest = sorted(set(V) - set(doubles))
    for omitted in combinations(rest, 2):
        m = tuple(1 + (i in doubles) - (i in omitted) for i in V)
        if m in seen_patterns:
            continue
        rotations = [m[t:] + m[:t] for t in V]
        seen_patterns.update(rotations)
        patterns += 1
        starts = [doubles[0]]*2 + [doubles[1]]*2 + sorted(set(rest)-set(omitted))
        rows = [[r for r in V if starts[r] == b] for b in V]
        lc = np.zeros_like(L0)
        for r, s in enumerate(starts):
            lc[:, s] += L0[:, r]
        base = np.array([sum(m[(c-j)%16] for j in range(4)) for c in V])
        deg = base + np.roll(lc, 4, axis=1)
        keep = (deg.min(axis=1) >= 4) & (deg.max(axis=1) == 6) & ((deg == 6).sum(axis=1) == 1)
        # Unique degree-six column breaks any residual start-pattern symmetry.
        cap = deg.argmax(axis=1)
        for t in range(1,16):
            if rotations[t] == m:
                keep &= cap < (cap+t)%16
        degree_count += int(keep.sum())
        if not keep.any():
            continue

        # I=[a,b+3] cyclically, with d starts from a through b.
        # The number of rows contained in I is sum_Istarts(m) - lc[b].
        # A disconnected proper union has surplus >=3 per component once
        # these connected-interval bounds hold.
        intervals = []
        req = [0]*16
        for b in V:
            excess = 0
            for d in range(1,13):
                a = (b-d+1)%16
                excess += m[a]-1
                req[b] = max(req[b], excess)
                if 0 <= excess <= m[b]:
                    intervals.append((a,b,d,excess))
        keep &= (lc >= req).all(axis=1)
        if not keep.any():
            continue
        L, C, D = L0[keep], lc[keep], deg[keep]
        K = len(L)
        expansion_count += K
        full = (1<<K)-1
        lng = [bits(L[:,r]) for r in V]
        high = [bits(D[:,c] > 4) for c in V]
        eq = {(b,e):bits(C[:,b] == e) for b in V for e in range(m[b]+1)}
        # Low rows are marked by singleton sets. Low columns are marked by
        # the 13 rows obtained by excluding their other three incident rows.
        unmarked = [[lng[r] & high[(starts[r]+j)%16] for j in range(5)] for r in V]
        incident = [[(r,(c-starts[r])%16) for r in V if (c-starts[r])%16 < 5] for c in V]
        for a,b,d,e in intervals:
            tight = eq[b,e]
            if not tight:
                continue
            # In a proper tight union all contained rows are forced into T.
            for off in range(d+3):
                c = (a+off)%16
                scope = tight & high[c]
                if not scope:
                    continue
                once_or_more = twice = 0
                present = []
                for r,j in incident[c]:
                    s = starts[r]
                    if (s-a)%16 >= d:
                        continue
                    q = scope
                    if s == b:
                        q &= ~lng[r]
                    if j == 4:
                        q &= lng[r]
                    if q:
                        twice |= once_or_more & q
                        once_or_more |= q
                        present.append((r,j,q))
                unique = once_or_more & ~twice
                if unique:
                    for r,j,q in present:
                        unmarked[r][j] &= ~(unique & q)

        num = np.zeros(K, dtype=np.uint8)
        for rr in unmarked:
            for z in rr:
                if z:
                    buf = z.to_bytes((K+7)//8, "little")
                    num += np.unpackbits(np.frombuffer(buf,dtype=np.uint8), bitorder="little", count=K)
        hist.update({i:int(v) for i,v in enumerate(np.bincount(num)) if v})
        i = int(num.argmin())
        if int(num[i]) < best:
            best = int(num[i])
            example = (starts[:], (4+L[i]).tolist(), D[i].tolist(),
                       [(r,(starts[r]+j)%16) for r in V for j in range(5)
                        if (unmarked[r][j] >> i) & 1])
        for i in np.flatnonzero(num <= 1):
            survivors.append(starts + (4+L[i]).tolist())

assert len(seen_patterns) == 120*91 and sum(hist.values()) == expansion_count
print("start multisets / rotation representatives:", len(seen_patterns), patterns)
print("matrix rotation orbits: degree profile, then expansion:", degree_count, expansion_count)
print("unmarked-entry histogram among expansion orbits:", sorted(hist.items()))
print("minimum example (starts, lengths, column degrees, unmarked row-column pairs):", example)
print("orbits with at most one forced high-to-high diagonal:", len(survivors))
if survivors:
    with tempfile.NamedTemporaryFile(prefix="ci16-match-",suffix=".npy",delete=False) as f:
        np.save(f,np.asarray(survivors,dtype=np.uint8),allow_pickle=False)
        print("survivor records [16 starts,16 lengths]:", f.name)
```
