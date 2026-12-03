```python
from collections import Counter
from functools import cache
import numpy as np

# An element g is identified by the simple-coroot coordinates of g^{-1}rho,
# with rho strictly dominant. Appending s_i reflects that vector in wall i.
class Coxeter:
    def __init__(self, cartan):
        self.A = cartan
        self.n = len(cartan)
        rho = (1,) * self.n
        self.vec = [rho]
        self.index = {rho: 0}
        self.length = [0]
        self.right = [[-1] * self.n]

    def step(self, g, i):
        h = self.right[g][i]
        if h >= 0:
            return h
        p = self.vec[g]
        assert p[i] != 0
        v = tuple(p[j] - self.A[j][i] * p[i] for j in range(self.n))
        L = self.length[g] + (1 if p[i] > 0 else -1)
        h = self.index.get(v)
        if h is None:
            h = len(self.vec)
            self.index[v] = h
            self.vec.append(v)
            self.length.append(L)
            self.right.append([-1] * self.n)
        assert self.length[h] == L
        self.right[g][i] = h
        self.right[h][i] = g
        return h

    def read(self, word):
        g = 0
        for i in word:
            g = self.step(g, i)
        return g

    def split(self, g):
        i = next(i for i, z in enumerate(self.vec[g]) if z < 0)
        return self.step(g, i), i

    @cache
    def word(self, g):
        if not g:
            return b""
        u, i = self.split(g)
        return self.word(u) + bytes([i])

    @cache
    def down(self, g):
        if not g:
            return ()
        u, i = self.split(g)
        # All single-letter deletions, including nonreduced products.
        d = (u,) + tuple(self.step(y, i) for y in self.down(u))
        assert len(set(d)) == len(d) == self.length[g]
        return d

W = Coxeter(((2,-1,0), (-2,2,-3), (0,-1,2)))
H = Coxeter(tuple(tuple((2,0,-1,-2)[i ^ j] for j in range(4))
                  for i in range(4)))
x = "bcbabcbacbcbabcba"
v = "abcbcbacbacbcbacbcbacbacbcbacb"
old = ("bcbabcbacbacbabcba", "bcbabcbacbcbacbcba")
abc = lambda s: bytes("abc".index(c) for c in s)
show = lambda g: "".join(str(i) for i in H.word(g)) or "e"

# Normal form h*k; k=0,1,2,3 denotes 1,a,c,ac.
def normal(word):
    h = k = 0
    for i in word:
        if i == 1:
            h = H.step(h, k)
        else:
            k ^= 1 if i == 0 else 2
    return h, k

X, r = normal(abc(x))
assert r == 2 and all(normal(abc(y))[1] != r for y in old)
print("intrinsic alphabet 0123 = s_1,s_a,s_c,s_ac; X =", show(X),
      "old detector projections =", [normal(abc(y))[1] for y in old],
      flush=True)

def ambient_fibers(red):
    f = [{0}, set(), set(), set()]
    for i in red:
        if i == 1:
            f = [s | {H.step(h, k) for h in s} for k, s in enumerate(f)]
        else:
            bit = 1 if i == 0 else 2
            f = [f[k] | f[k ^ bit] for k in range(4)]
    return f

def run(j):
    raw = abc(v + "acb"*j)
    w = W.read(raw)
    red = raw if W.length[w] == len(raw) else W.word(w)
    f = ambient_fibers(red)
    amb = sum(map(len, f))
    if j == 0:
        assert amb == 11520 and len(red) == 30
    S = f[r]
    assert X in S
    nonmax = set()
    for g in S:
        nonmax.update(H.down(g))
        for i, z in enumerate(H.vec[g]):
            if z < 0:
                assert H.step(g, i) in S
    assert nonmax <= S
    tops = sorted(S - nonmax, key=H.word)
    print("j", j, "ambient length,size", len(red), amb, "fiber", len(S),
          "maxima by intrinsic length",
          sorted(Counter(H.length[t] for t in tops).items()), flush=True)

    pad = len(H.vec)
    Lmax = max(H.length[t] for t in tops)
    down = np.full((pad+1, Lmax), pad, dtype=np.int32)
    for g in S:
        d = H.down(g)
        down[g, :len(d)] = d
    right = np.asarray(H.right, dtype=np.int32)
    length = np.asarray(H.length, dtype=np.int32)
    member = np.zeros(pad, dtype=bool)
    local = np.full(pad+1, -1, dtype=np.int32)
    hist, Xstats = Counter(), Counter()
    pairs = positives = x_present = 0
    best, sample, xsample = None, None, None
    prev, stack = b"", [np.array([0], dtype=np.int32)]

    for t in tops:
        word = H.word(t)
        L = len(word)
        p = 0
        while p < min(len(prev), L) and prev[p] == word[p]:
            p += 1
        del stack[p+1:]
        # Rebuild I_t by subwords of this reduced intrinsic word. Only the
        # prefix intervals common to consecutive tops are reused.
        for i in word[p:]:
            a = stack[-1]
            b = right[a, i]
            assert np.all(b >= 0)
            member[a] = True
            stack.append(np.concatenate((a, b[~member[b]])))
            member[a] = False
        prev = word
        ids = stack[-1]
        n = len(ids)
        pairs += n
        local[ids] = np.arange(n, dtype=np.int32)
        local[pad] = n
        ld = local[down[ids, :L]]
        assert np.all(ld >= 0)
        lens = length[ids]
        up = np.bincount(ld.ravel(), minlength=n+1)[:n]
        degree = up + lens
        assert np.all(degree >= L) and degree[local[t]] == L
        pos = degree > L
        positives += int(pos.sum())
        det = np.bincount(ld[pos].ravel(), minlength=n+1)[:n]

        # Independently propagate positivity down covers, not just one edge.
        reach = pos.copy()
        lens_pad = np.append(lens, -2)
        for k in range(L, 0, -1):
            children = ld[reach & (lens == k)].ravel()
            reach[children[lens_pad[children] == k-1]] = True

        def example(u):
            above = np.zeros(n+1, dtype=bool)
            above[u] = True
            for k in range(int(lens[u])+1, L+1):
                rows = np.flatnonzero(lens == k)
                above[rows] = above[ld[rows]].any(axis=1)
            zz = np.flatnonzero(above[:n] & pos)
            z = zz[np.argmin(lens[zz])]
            nb = np.flatnonzero((ld == u).any(axis=1))
            assert len(nb) == up[u] and int(pos[nb].sum()) == det[u]
            return dict(top=show(t), size=n, source=show(ids[u]),
                        degree=int(degree[u]), positive=show(ids[z]),
                        positive_degree=int(degree[z]),
                        upward=sorted((show(ids[h]), int(degree[h])) for h in nb))

        u = local[X]
        if u >= 0:
            x_present += 1
            Xstats[int(degree[u]-L), bool(reach[u]), int(det[u])] += 1
            if xsample is None and not pos[u] and reach[u]:
                xsample = example(u)
        qual = np.flatnonzero(reach & ~pos)
        if len(qual):
            counts = np.bincount(det[qual])
            hist.update({k: int(c) for k, c in enumerate(counts) if c})
            u = qual[np.argmin(det[qual])]
            if best is None or det[u] < best:
                best = int(det[u])
                sample = example(u)
                if best == 0:
                    print("CANDIDATE", sample, flush=True)
        local[ids] = -1

    print("j", j, "principal source-top pairs", pairs, "positive pairs", positives,
          "qualifying zero histogram(detectors:count)", sorted(hist.items()),
          "X present/total", (x_present, len(tops)),
          "X histogram (q,positive weakly above,detectors):count",
          sorted(Xstats.items()), flush=True)
    if sample is not None:
        print("minimum-detector example", sample, flush=True)
    if xsample is not None:
        print("qualifying X example", xsample, flush=True)

for j in range(5):
    run(j)
```
