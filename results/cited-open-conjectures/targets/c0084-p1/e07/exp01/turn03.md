```python
import numpy as np
from collections import Counter
from scipy.sparse import csr_matrix

S = "abcd"
adj = ((1, 2, 3), (0, 2, 3), (0, 1), (0, 1))
P = "abc" * 12

def reflect(H, i):
    K = H.copy()
    K[:, i] = -H[:, i]
    for j in adj[i]:
        K[:, j] += H[:, i]
    return K

def keys(H):
    return np.ascontiguousarray(H).view("V32").ravel()

def make_index(H):
    order = np.argsort(keys(H))
    sorted_keys = keys(H)[order]
    def find(K):
        k = keys(K)
        idx = np.minimum(np.searchsorted(sorted_keys, k), len(H)-1)
        return np.where(sorted_keys[idx] == k, order[idx], -1).astype(np.int32)
    return find

class Family:
    def __init__(self, word):
        H = np.ones((1, 4), dtype=np.int64)
        L = np.zeros(1, np.int32)
        top = 0
        self.stage = [(len(H), top)]
        batches = []
        find = make_index(H)
        for c in word[::-1]:
            i = S.index(c)
            target = reflect(H[top:top+1], i)
            asc = np.flatnonzero(H[:, i] > 0)
            K = reflect(H[asc], i)
            new = find(K) < 0
            parents = asc[new]
            a = len(H)
            H = np.concatenate((H, K[new]))
            L = np.r_[L, L[parents]+1]
            batches.append((a, len(H), i, parents))
            find = make_index(H)
            top = int(find(target)[0])
            self.stage.append((len(H), top))
        step = np.vstack((np.stack([find(reflect(H, i)) for i in range(4)], axis=1),
                          np.full((1, 4), -1, np.int32)))
        self.H, self.L, self.find = H, L, find
        self.parent = np.full(len(H), -1, np.int32)
        self.char = np.full(len(H), -1, np.int8)
        D = np.full((len(H), int(L.max())), -1, np.int32)
        R = np.empty((len(H), 2), np.int32)
        R[0] = step[0, 2:4]
        for lo, hi, i, parents in batches:
            if hi > lo:
                self.parent[lo:hi], self.char[lo:hi] = parents, i
                R[lo:hi] = step[R[parents], i]
                D[lo:hi, 0] = parents
                D[lo:hi, 1:] = step[D[parents, :-1], i]
        assert (R >= 0).all() and np.array_equal((D >= 0).sum(1), L)
        self.mj = (L[R] < L[:, None]).all(1)
        self.ptr = np.r_[0, np.cumsum(L)].astype(np.int32)
        self.flat = D[D >= 0]
        self.U = csr_matrix((np.ones(len(self.flat), np.int8), self.flat, self.ptr),
                            shape=(len(H), len(H))).T.tocsr()
    def degrees(self, stage):
        m, top = self.stage[stage]
        d = self.L[:m] + np.bincount(self.flat[:self.ptr[m]], minlength=m)
        assert d[top] == stage and d.min() >= stage
        return d
    def up(self, x, m):
        a,b = self.U.indptr[x:x+2]
        arr = self.U.indices[a:b]
        return arr[:np.searchsorted(arr, m)]
    def word(self, x):
        out = ""
        while x:
            out += S[self.char[x]]
            x = self.parent[x]
        return out

old = Family(P+"d")
base = {}
for n in range(4, 37):
    d0 = old.degrees(n+1)
    records = []
    for x in np.flatnonzero(old.mj[:len(d0)] & (d0 == n+1)):
        up = old.up(x, len(d0))
        pos = up[d0[up] > n+1]
        records.append((int(x), pos[old.mj[pos]], pos[~old.mj[pos]]))
    base[n] = d0, records

totals, unique, delta = Counter(), set(), Counter()
best, detail = None, None
for k in range(1, 37):
    g = Family(P[:-k] + "d" + P[-k:] + "d")
    ix = g.find(old.H)
    assert (ix >= 0).all()
    for n in range(max(4,k), 37):
        ell = n+2
        m, w = g.stage[ell]
        if g.L[w] != ell:
            continue
        unique.add(tuple(g.H[w]))
        d = g.degrees(ell)
        d0, rows = base[n]
        A = d[ix[:len(d0)]] - d0
        # Directly count downward-edge deletions at new vertices into old ones.
        isold = np.zeros(m, bool)
        isold[ix[:len(d0)]] = True
        mask = np.repeat(~isold, g.L[:m])
        new_to_old = np.bincount(g.flat[:g.ptr[m]][mask], minlength=m)[ix[:len(d0)]]
        assert np.array_equal(A, new_to_old)
        for v, cnt in zip(*np.unique(A, return_counts=True)):
            delta[int(v)] += int(cnt)
        if not A.min():
            totals["cuts_with_any_A0"] += 1
        p = P[-n:]
        u, v = p[:-k], p[-k:]
        interior = bool(set(u) & set("ab") and set(v) & set("ab"))
        for x, good, exc in rows:
            if not len(good):
                totals["no_old_eligible_witness"] += 1
                continue
            totals["old_eligible_witness"] += 1
            if A[x] != 1:
                totals["old_witness_source_became_positive"] += 1
                continue
            totals["old_witness_source_stayed_zero"] += 1
            live_mask = d[ix[good]] > ell
            if not live_mask.all():
                totals["lost_at_least_one_old_witness_while_source_zero"] += 1
            assert live_mask.any()
            if not interior:
                continue
            totals["interior_old_witness_source_stayed_zero"] += 1
            X = int(ix[x])
            up = g.up(X, m)
            elig = up[g.mj[up]]
            live = elig[d[elig] > ell]
            excl = ix[exc[d[ix[exc]] > ell]]
            jump = int(min(g.L[live]-g.L[X]))
            if len(excl):
                totals["interior_excluded_survived_with_source_zero_and_old_witness"] += 1
            score = (bool(len(excl)), jump > 1, not live_mask.all(), -n, -len(elig), -len(u))
            if best is None or score > best:
                best = score
                z = int(excl[0] if len(excl) else live[0])
                detail = dict(n=n, u=u, v=v, w1=u+"d"+v+"d", ell=ell,
                              size=m, x=g.word(X), lx=int(g.L[X]), dx=int(d[X]),
                              z=g.word(z), lz=int(g.L[z]), dz=int(d[z]),
                              z_is_excluded=not bool(g.mj[z]),
                              old_eligible_positive=sorted((old.word(y), int(d0[y]), int(A[y]))
                                                           for y in good),
                              eligible=sorted((int(g.L[y]-g.L[X]), g.word(y), int(d[y]))
                                              for y in elig))
print("Distinct reduced tops:", len(unique))
print("A distribution over all old vertices, counting cuts:", sorted(delta.items()))
print("Trial breakdown:", dict(totals))
print("Genuinely interior example:", detail)
```
