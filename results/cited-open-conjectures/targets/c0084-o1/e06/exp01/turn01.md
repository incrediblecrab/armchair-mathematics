```python
from collections import Counter
from functools import cache

N = 13

def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

class Ball:
    def __init__(self, p):
        # Column-major matrices on simple roots; right multiplication by s_i.
        A = ((2, -1, 0), (-p, 2, -3), (0, -1, 2))
        identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)
        matrices, index = [identity], {identity: 0}
        self.word, self.step, parent = [()], [[-1]*3], [None]
        for v, M in enumerate(matrices):
            if len(self.word[v]) == N:
                break
            for i in range(3):
                K = tuple(M[3*j+k] - A[i][j]*M[3*i+k]
                          for j in range(3) for k in range(3))
                u = index.get(K)
                if u is None:
                    u = index[K] = len(matrices)
                    matrices.append(K)
                    self.word.append(self.word[v] + (i,))
                    self.step.append([-1]*3)
                    parent.append((v, i))
                assert self.step[u][i] in (-1, v)
                self.step[v][i], self.step[u][i] = u, v

        self.L = list(map(len, self.word))
        self.I, self.up = [1], [0]*len(self.word)
        for v in range(1, len(self.word)):
            a = self.word[v]
            b, i = parent[v]
            ideal = self.I[b]
            for u in members(self.I[b]):
                t = self.step[u][i]
                assert t >= 0
                ideal |= 1 << t
            self.I.append(ideal)

            down = {self.eval(a[:j] + a[j+1:]) for j in range(len(a))}
            assert len(down) == len(a)
            cover_ideal = 1 << v
            for u in down:
                drop = self.L[v] - self.L[u]
                assert drop > 0 and drop % 2 == 1 and (ideal >> u) & 1
                self.up[u] |= 1 << v
                if drop == 1:
                    cover_ideal |= self.I[u]
            assert cover_ideal == ideal

    def eval(self, word):
        v = 0
        for i in word:
            v = self.step[v][i]
            assert v >= 0
        return v

    def name(self, v):
        return ''.join(map(str, self.word[v])) or 'e'

    @cache
    def profile(self, w):
        I = self.I[w]
        q = {v: self.L[v] + (self.up[v] & I).bit_count() - self.L[w]
             for v in members(I)}
        assert min(q.values()) >= 0
        pos = below_pos = 0
        for v, defect in q.items():
            if defect:
                pos |= 1 << v
                below_pos |= self.I[v]
        return q, pos, below_pos

def detail(G, w, x):
    q, pos, _ = G.profile(w)
    z = next((v for v in members(pos) if v != x and (G.I[v] >> x) & 1), None)
    def star(v):
        return [(G.name(y), G.L[y], G.L[w] + q[y])
                for y in members(G.up[v] & G.I[w])]
    return dict(w=G.name(w), x=G.name(x), qx=q[x],
                upward_star_word_length_degree=star(x),
                positive_above=None if z is None else
                dict(z=G.name(z), qz=q[z], upward_star=star(z)))

O, H = Ball(1), Ball(3)
projection = [O.eval(a) for a in H.word]
lifts = [[] for _ in O.word]
for v, u in enumerate(projection):
    if H.L[v] == O.L[u]:
        lifts[u].append(v)

# Independent exhaustion of reduced-expression lifts by all possible final letters.
for u in range(1, len(O.word)):
    by_descent = {H.step[v][i] for i, t in enumerate(O.step[u])
                  if t >= 0 and O.L[t] + 1 == O.L[u] for v in lifts[t]}
    assert by_descent == set(lifts[u])

sw, sx = (O.eval(map(int, a)) for a in ("102102121", "212"))
old_seed_det = O.up[sx] & O.profile(sw)[1]
assert {O.eval(map(int, a)) for a in ("0212", "121212")} == set(members(old_seed_det))
print("SEED OLD", detail(O, sw, sx))
for w in lifts[sw]:
    for x in lifts[sx]:
        if (H.I[w] >> x) & 1:
            print("SEED LIFT", detail(H, w, x))
            print("  positive neighbor -> old projection",
                  [(H.name(y), O.name(projection[y]))
                   for y in members(H.up[x] & H.profile(w)[1])])
        else:
            print("SEED INCOMPARABLE", H.name(w), H.name(x))

old, new = Counter(), Counter()
old_det_hist, split, retention, qx_hist = Counter(), Counter(), Counter(), Counter()
by_length = {n: Counter() for n in range(6, N+1)}
best = hit = None
best_key = None
for ow, n in enumerate(O.L):
    if n < 6:
        continue
    oq, opos, obelow = O.profile(ow)
    starts = []
    old["tops"] += 1
    for ox, d in oq.items():
        if O.L[ox] != n-6:
            continue
        old["corank6_pairs"] += 1
        if d == 0:
            old["zero"] += 1
            if (obelow >> ox) & 1:
                od = O.up[ox] & opos
                old_det_hist[od.bit_count()] += 1
                starts.append((ox, od))
    if not starts:
        continue
    old["selected_tops"] += 1
    old["selected_pairs"] += len(starts)
    row = by_length[n]
    row["old_pairs"] += len(starts)
    for w in lifts[ow]:
        new["top_lifts"] += 1
        q, pos, below = H.profile(w)
        for ox, od in starts:
            for x in lifts[ox]:
                new["cartesian_pairs"] += 1
                if not (H.I[w] >> x) & 1:
                    new["incomparable"] += 1
                    continue
                new["tested"] += 1
                row["tested"] += 1
                qx_hist[q[x]] += 1
                if q[x]:
                    continue
                new["zero"] += 1
                if not (below >> x) & 1:
                    new["zero_regular_above"] += 1
                    continue
                new["zero_needing_detection"] += 1
                row["need"] += 1
                det = list(members(H.up[x] & pos))
                inherited = [projection[y] for y in det if (od >> projection[y]) & 1]
                other = len(det) - len(inherited)
                split[len(inherited), other] += 1
                retention[od.bit_count(), len(set(inherited))] += 1
                key = (len(det), len(inherited), n, H.word[w], H.word[x])
                if best_key is None or key < best_key:
                    best_key, best = key, (ow, ox, w, x)
                if not det:
                    row["hits"] += 1
                    if hit is None:
                        hit = (ow, ox, w, x)

print("BALL SIZES old,new", len(O.word), len(H.word))
print("OLD", dict(old), "detector histogram", sorted(old_det_hist.items()))
print("LIFTED", dict(new), "start-defect histogram", sorted(qx_hist.items()))
print("PER LENGTH", {n: dict(c) for n, c in by_length.items()})
print("SPLIT (#neighbors projecting to old detectors, #other positive neighbors):",
      sorted(split.items()))
print("RETENTION (#old detectors, #distinct old detectors represented):",
      sorted(retention.items()))
print("HITS", split[0, 0])
if best is not None:
    ow, ox, w, x = hit if hit is not None else best
    print("HIT" if hit is not None else "FEWEST DETECTORS", detail(H, w, x))
    print("OLD PARENT", detail(O, ow, ox))
    print("DETECTOR PROJECTIONS", [(H.name(y), O.name(projection[y]))
                                   for y in members(H.up[x] & H.profile(w)[1])])
```
