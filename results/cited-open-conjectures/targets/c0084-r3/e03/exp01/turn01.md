```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import numpy as np

def mask(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

class Planes:
    def __init__(self, n, k):
        self.n, self.k = n, k
        def enc(v):
            return v - 1 if v > 0 else 2*n + v
        blocks, windows = [], []
        self.index = {}
        for mags in combinations(range(1, n+1), k):
            tail = [enc(-a) for a in range(1, n+1) if a not in mags]
            for signs in product((1, -1), repeat=k):
                block = tuple(a*s for a, s in zip(mags, signs))
                self.index[frozenset(block)] = len(blocks)
                b = sorted(map(enc, block))
                blocks.append(b)
                windows.append(b[::-1] + tail)
        b = np.array(blocks, dtype=np.int16)
        h = self.h = np.array(windows, dtype=np.int16)
        N = len(b)
        self.L = (h >= n).sum(axis=1)
        for i, j in combinations(range(n), 2):
            self.L += h[:, i] > h[:, j]
            self.L += h[:, i] > 2*n-1-h[:, j]

        # le[w,x] is x <= w, using sorted first blocks of maximal lifts.
        le = self.le = np.ones((N, N), dtype=bool)
        for j in range(k):
            le &= b[None, :, j] <= b[:, None, j]
        self.ideal = [mask(row) for row in le]
        self.above = [mask(row) for row in le.T]

        # (i,i,-1) flips i; (i,j,s) sends i to s*j and j to s*i.
        self.labels = [(i,i,-1) for i in range(1,n+1)] + [
            (i,j,s) for i,j in combinations(range(1,n+1),2) for s in (1,-1)]
        self.label_id = {t:i for i,t in enumerate(self.labels)}
        maps = []
        for i,j,s in self.labels:
            m = np.arange(2*n, dtype=np.int16)
            for a,c in ((i,s*j), (-i,-s*j), (j,s*i), (-j,-s*i)):
                m[enc(a)] = enc(c)
            maps.append(m)
        self.maps = np.array(maps)
        assert len(maps) == n*n
        reflected = self.maps[:, h]
        powers = np.array([(2*n)**j for j in range(k)], dtype=np.int32)
        lut = np.full((2*n)**k, -1, dtype=np.int32)
        lut[b @ powers] = np.arange(N)
        ids = lut[np.sort(reflected[:, :, :k], axis=-1) @ powers]
        assert ids.min() >= 0
        self.img = ids.T.copy()
        self.literal = (reflected == h[ids]).all(axis=-1).T.copy()
        self.up, self.upmask = [], []
        for x in range(N):
            ts = np.flatnonzero(self.literal[x] & (self.L[self.img[x]] > self.L[x]))
            edges = [(int(t), int(self.img[x,t])) for t in ts]
            assert all(le[y,x] and y != x for t,y in edges)
            assert len({y for t,y in edges}) == len(edges)
            self.up.append(edges)
            self.upmask.append(sum(1 << y for t,y in edges))
        self.rows = {}

    def row(self, w):
        if w not in self.rows:
            # One summand per ambient reflection, including nonmaximal images.
            d = self.le[w][self.img].sum(axis=1, dtype=np.int16)
            assert d[w] == self.L[w] and np.all(d[self.le[w]] >= self.L[w])
            self.rows[w] = d, self.ideal[w] & mask(d > self.L[w])
        return self.rows[w]

    def decode(self, row):
        return tuple(int(a+1 if a < self.n else a-2*self.n) for a in row)

    def win(self, u):
        return self.decode(self.h[u])

    def detail(self, x, w):
        d, pos = self.row(w)
        wit = self.above[x] & pos
        z = (wit & -wit).bit_length()-1 if wit else None
        return dict(x=self.win(x), w=self.win(w), length_w=int(self.L[w]),
                    degree_x=int(d[x]),
                    witness=(self.win(z), int(d[z])) if z is not None else None,
                    maximal_up=[(self.labels[t], self.win(y), int(d[y]))
                                for t,y in self.up[x] if self.le[w,y]])

def search(n):
    B = Planes(n+1, 4)
    if n == 5:
        x = B.index[frozenset((-4,3,2,1))]
        w = B.index[frozenset((-1,-2,-5,3))]
        t = B.label_id[2,5,1]
        print("Proposed B6 pair:", B.detail(x,w))
        print("Inherited (2,5,+1) literal window:", B.decode(B.maps[t,B.h[x]]),
              "maximal:", bool(B.literal[x,t]), "in ideal:", bool(B.le[w,B.img[x,t]]),
              flush=True)

    A = Planes(n, 3)
    seeds, base_hist = [], Counter()
    for w in range(len(A.h)):
        d, pos = A.row(w)
        for a in np.flatnonzero(A.le[w] & (d == A.L[w])):
            x = int(a)
            if not (pos & A.above[x]):
                continue
            det = pos & A.upmask[x]
            base_hist[det.bit_count()] += 1
            if det.bit_count() == 1:
                y = det.bit_length()-1
                t, = [t for t,v in A.up[x] if v == y]
                seeds.append((x,w,t))
    print("Source rank", n, "P3 intervals needing detection by detector count:",
          dict(sorted(base_hist.items())), flush=True)

    @lru_cache(None)
    def insertions(u):
        block = A.win(u)[:3]
        out = []
        for g in range(1,n+2):
            shifted = [v + ((1 if v > 0 else -1) if abs(v) >= g else 0)
                       for v in block]
            for sign in (1,-1):
                out.append((g,sign,B.index[frozenset(shifted+[sign*g])]))
        return out

    stats = [Counter(), Counter()]
    hist = [Counter(), Counter()]
    blocked_q = [Counter(), Counter()]
    examples = {}
    distinct = [set(), set()]
    for a,b,t in seeds:
        i,j,s = A.labels[t]
        for gx,sx,x in insertions(a):
            r = B.label_id[i+int(i>=gx), j+int(j>=gx), s]
            blocked = not B.literal[x,r]
            for gw,sw,w in insertions(b):
                mode = int(gx != gw)
                C = stats[mode]
                C["attempts"] += 1
                if not B.le[w,x]:
                    continue
                C["comparable"] += 1
                distinct[mode].add((x,w))
                d, pos = B.row(w)
                q = int(d[x]-B.L[w])
                if blocked:
                    C["blocked_nonmaximal"] += 1
                    blocked_q[mode][q] += 1
                if q:
                    continue
                C["zero_bottom"] += 1
                if blocked:
                    C["blocked_zero"] += 1
                if not (pos & B.above[x]):
                    continue
                C["zero_with_witness"] += 1
                kdet = (pos & B.upmask[x]).bit_count()
                if not kdet:
                    C["counterexamples"] += 1
                if blocked:
                    C["blocked_zero_with_witness"] += 1
                    hist[mode][kdet] += 1
                tag = "failure" if not kdet else "blocked_with_replacement" if blocked else None
                if tag and (mode,tag) not in examples:
                    examples[mode,tag] = dict(
                        source=(A.win(a),A.win(b),A.labels[t]),
                        inserted=(sx*gx,sw*gw), inherited=B.labels[r],
                        inherited_window=B.decode(B.maps[r,B.h[x]]),
                        **B.detail(x,w))
    for mode,name in enumerate(("common gap","unequal gaps (separate tally)")):
        print(n, name, dict(stats[mode]), "distinct comparable pairs", len(distinct[mode]),
              "bottom defects when blocked", dict(sorted(blocked_q[mode].items())),
              "replacement counts when blocked+zero+witness", dict(sorted(hist[mode].items())))
    for tag,ex in examples.items():
        print(n,tag,ex)
    print("Finished source rank", n, flush=True)

for n in range(5,9):
    search(n)
```
