```python
import numpy as np
from collections import Counter
from functools import lru_cache

# v consists of the simple-coroot pairings of w^{-1} rho, with rho regular
# dominant. Thus v identifies w exactly, and v[i]<0 tests a right descent.
class Group:
    def __init__(self, names, cartan):
        self.names = names
        self.cols = list(zip(*cartan))
        e = (1,) * len(names)
        self.index = {e: 0}
        self.v = [e]
        self.parent = [0]
        self.last = [-1]
        self.length = [0]

    def reflect(self, v, s):
        return tuple(x - a*v[s] for x, a in zip(v, self.cols[s]))

    def intern(self, v):
        g = self.index.get(v)
        if g is not None:
            return g
        s = next(i for i, x in enumerate(v) if x < 0)
        p = self.intern(self.reflect(v, s))
        g = len(self.v)
        self.index[v] = g
        self.v.append(v)
        self.parent.append(p)
        self.last.append(s)
        self.length.append(self.length[p] + 1)
        return g

    def step(self, g, s):
        return self.intern(self.reflect(self.v[g], s))

    def word(self, g):
        letters = []
        while g:
            letters.append(self.names[self.last[g]])
            g = self.parent[g]
        return ''.join(reversed(letters)) or 'e'

class Ideals:
    def __init__(self, G):
        self.G = G
        n = self.n = len(G.v)
        kmax = max(G.length)
        l = self.l = np.array(G.length + [-100], dtype=np.int32)
        R = np.array([[G.index.get(G.reflect(v,s), n) for s in range(len(G.names))]
                      for v in G.v], dtype=np.int32)
        par = np.array(G.parent, dtype=np.int32)
        last = np.array(G.last, dtype=np.int32)
        down = self.down = np.full((n,kmax), n, dtype=np.int32)
        for k in range(1,kmax+1):
            for s in range(len(G.names)):
                gs = np.flatnonzero((l[:n] == k) & (last == s))
                ps = par[gs]
                if k > 1:
                    down[gs,:k-1] = R[down[ps,:k-1],s]
                down[gs,k-1] = ps
                assert np.all(down[gs,:k] != n)
        self.cover = np.where(l[down] == l[:n,None]-1, down, n).astype(np.int32)
        for g, k in enumerate(G.length):
            ds = down[g,:k]
            assert len(set(ds)) == k and np.all(l[ds] < k)

        @lru_cache(None)
        def interval(g):
            if g == 0:
                return np.array([0], dtype=np.int32)
            old = interval(G.parent[g])
            moved = R[old,G.last[g]]
            assert np.all(moved != n)
            return np.union1d(old,moved)
        self.interval = interval

    def defects(self, w):
        I = self.interval(w)
        # Each deletion of one letter of a reduced word gives a distinct
        # lower reflection neighbor; keep deletions even when not reduced.
        q = self.l + np.bincount(self.down[I].ravel(), minlength=self.n+1) - self.l[w]
        q[self.n] = -100
        assert q[w] == 0 and np.all(q[I] >= 0)
        return I, q

    def maxima(self, S):
        n = self.n
        assert len(np.unique(S)) == len(S)
        inside = np.zeros(n+1, dtype=bool)
        inside[S] = inside[n] = True
        assert inside[self.down[S]].all()
        nonmax = np.zeros(n+1, dtype=bool)
        nonmax[self.cover[S]] = True
        return S[~nonmax[S]]

def intrinsic_test(K, tops):
    G, n, l = K.G, K.n, K.l
    counts, rises, lengths = Counter(), Counter(), Counter()
    best_example = None
    highest_rise = 0
    for w, source in sorted(tops.items()):
        I, q = K.defects(w)
        L = int(l[w])
        lengths[L] += 1
        counts['tops'] += 1
        counts['pairs'] += len(I)
        counts['zeros'] += int(np.sum(q[I] == 0))
        P = I[q[I] > 0]
        if not len(P):
            continue
        counts['tops_with_positivity'] += 1
        reaches = np.zeros(n+1, dtype=bool)
        reaches[P] = True
        detector = np.full(n+1, n, dtype=np.int32)
        ranks = l[I]
        for k in range(L,0,-1):
            row = I[ranks == k]
            pp = row[q[row] > 0]
            if len(pp):
                detector[K.down[pp]] = pp[:,None]
            active = row[reaches[row]]
            if len(active):
                reaches[K.cover[active]] = True
        B = I[(q[I] == 0) & reaches[I]]
        if not len(B):
            continue
        counts['tops_with_zero_below_positive'] += 1
        counts['zeros_below_positive'] += len(B)
        for x in B:
            x = int(x)
            z = int(detector[x])
            if z == n:
                counts['undetected'] += 1
            else:
                rise = int(l[z] - l[x])
                rises[rise] += 1
                if rise > highest_rise:
                    highest_rise = rise
                    best_example = dict(source=source, w=G.word(w), x=G.word(x),
                                        z=G.word(z), lengths=(L,int(l[x]),int(l[z])),
                                        degrees=(L,int(L+q[z])), interval_size=len(I),
                                        minimum_detector_rise=rise)
        D = B[detector[B] != n]
        for y in D:
            cs = K.cover[y]
            xs = cs[(cs != n) & (q[cs] == 0) & (detector[cs] == n)]
            counts['U_to_D_covers'] += len(xs)
            if len(xs) and counts['U_to_D_covers'] == len(xs):
                x, z = int(xs[0]), int(detector[y])
                up = I[np.any(K.down[I] == x, axis=1)]
                print('FAILURE', dict(source=source,w=G.word(w),x=G.word(x),
                      y=G.word(y),z=G.word(z),L=L,interval_size=len(I),
                      degrees_xyz=[int(L+q[t]) for t in (x,y,z)],
                      all_up=[(G.word(t),int(L+q[t])) for t in up]), flush=True)
    assert bool(counts['undetected']) == bool(counts['U_to_D_covers'])
    print('intrinsic totals', dict(counts), 'undetected', counts['undetected'],
          'U_to_D', counts['U_to_D_covers'])
    print('distinct intrinsic tops by length', sorted(lengths.items()))
    print('minimum detector rises', sorted(rises.items()), 'example', best_example)

A = Group('abc', ((2,-2,0),(-1,2,-1),(0,-3,2)))
g = 0
while g < len(A.v):
    if A.length[g] < 20:
        for s in range(3):
            A.step(g,s)
    g += 1
print('ambient ball', len(A.v), flush=True)
AI = Ideals(A)

K = Group('abr', ((2,-2,-2),(-1,2,-1),(-1,-1,2)))
projection = [0]
parity = [0]
for g in range(1,len(A.v)):
    p, s = A.parent[g], A.last[g]
    h, j = projection[p], parity[p]
    if s == 2:
        j ^= 1
    else:
        h = K.step(h, (2 if j else 1) if s == 1 else 0)
    projection.append(h)
    parity.append(j)
projection = np.array(projection,dtype=np.int32)
parity = np.array(parity,dtype=np.int8)
assert len(set(zip(projection,parity))) == len(A.v)
KI = Ideals(K)

tops = {}
eligible = Counter()
slice_sizes = Counter()
ambient_pairs = 0
for H in range(len(A.v)):
    I, q = AI.defects(H)
    ambient_pairs += len(I)
    P = I[q[I] > 0]
    # Some zero lies below positivity iff some zero is covered by a positive.
    if not len(P) or not np.any(q[AI.cover[P]] == 0):
        continue
    eligible[A.length[H]] += 1
    for j in (0,1):
        S = projection[I[parity[I] == j]]
        if len(S):
            M = KI.maxima(S)
            slice_sizes[len(M)] += 1
            for w in M:
                tops.setdefault(int(w), (A.word(H),j))
print('ambient pairs',ambient_pairs,'eligible tops by length',sorted(eligible.items()))
print('slices by number of intrinsic maxima',sorted(slice_sizes.items()),
      'distinct intrinsic tops',len(tops), flush=True)
intrinsic_test(KI, tops)
```
