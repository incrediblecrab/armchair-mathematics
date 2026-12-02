```python
import numpy as np
from scipy.sparse import csr_matrix
from collections import Counter
from time import monotonic

clock = monotonic()
abc = "abcd"
p36 = "abc" * 12
adj = ((1, 2, 3), (0, 2, 3), (0, 1), (0, 1))

# h(w) = (<w rho, alpha_i^vee>)_i with all four initial pairings 1.
# rho is strictly dominant, so this is an injective key. At most 38
# simple steps are taken; each step at most doubles the largest entry.
def left(h, s):
    a = h.copy()
    for j in adj[s]:
        a[:, j] += h[:, s]
    a[:, s] = -h[:, s]
    return a

class Index:
    def __init__(self, h):
        self.lo, self.hi = h.min(0), h.max(0)
        self.rad = list(map(int, self.hi - self.lo + 1))
        self.packed = np.prod(self.rad, dtype=object) <= 2**64
        keys = self.keys(h)
        self.order = np.argsort(keys)
        self.keys_sorted = keys[self.order]
        assert np.all(self.keys_sorted[1:] != self.keys_sorted[:-1])

    def keys(self, h):
        if not self.packed:
            return np.ascontiguousarray(h).view("V32").ravel()
        v = (h - self.lo).astype(np.uint64)
        r = v[:, 0].copy()
        for i in (1, 2, 3):
            r *= np.uint64(self.rad[i])
            r += v[:, i]
        return r

    def lookup(self, h):
        ans = np.full(len(h), -1, np.int32)
        ids = np.flatnonzero(((h >= self.lo) & (h <= self.hi)).all(1))
        if ids.size:
            k = self.keys(h[ids])
            at = np.minimum(np.searchsorted(self.keys_sorted, k), len(self.order)-1)
            ok = self.keys_sorted[at] == k
            ans[ids[ok]] = self.order[at[ok]]
        return ans

class Ideal:
    def __init__(self, word):
        h = np.ones((1, 4), dtype=np.int64)
        index = Index(h)
        self.ends = [1]
        self.batches = []
        self.products = [0]
        self.L = np.zeros(1, np.int32)
        for char in reversed(word):
            s = abc.index(char)
            ids = np.flatnonzero(h[:, s] > 0)
            a = left(h[ids], s)
            fresh = index.lookup(a) < 0
            parents = ids[fresh].astype(np.int32)
            oldN = len(h)
            image = left(h[self.products[-1]:self.products[-1]+1], s)
            h = np.concatenate((h, a[fresh]))
            self.L = np.r_[self.L, self.L[parents] + 1]
            self.batches.append((oldN, len(h), s, parents))
            self.ends.append(len(h))
            index = Index(h)
            self.products.append(int(index.lookup(image)[0]))
            assert self.products[-1] >= 0
        self.h, self.index = h, index
        size = len(h)
        st = np.full((size+1, 4), -1, np.int32)
        for s in range(4):
            st[:size, s] = index.lookup(left(h, s))
        self.step = st
        maxlen = int(self.L.max())
        down = np.full((size, maxlen), -1, np.int32)
        self.parent = np.full(size, -1, np.int32)
        self.letter = np.full(size, -1, np.int8)
        right = np.full((size, 2), -1, np.int32)
        right[0] = st[0, 2:4]
        for lo, hi, s, par in self.batches:
            if lo == hi:
                continue
            self.parent[lo:hi], self.letter[lo:hi] = par, s
            # Single deletions of a fixed reduced expression s * parent.
            # Do NOT discard products with length drop greater than one.
            down[lo:hi, 0] = par
            down[lo:hi, 1:] = st[down[par, :-1], s]
            right[lo:hi] = st[right[par], s]
        assert np.all((down >= 0).sum(axis=1) == self.L)
        assert np.all(right >= 0)
        self.maximal = (self.L[right] < self.L[:, None]).all(axis=1)
        self.down = down
        self.ptr = np.r_[0, np.cumsum(self.L)].astype(np.int32)
        self.flat = down[down >= 0]
        mat = csr_matrix((np.ones(len(self.flat), np.int8), self.flat, self.ptr),
                         shape=(size, size))
        self.up = mat.T.tocsr()
        self.levels = [np.flatnonzero(self.L == j) for j in range(maxlen+1)]

    def degrees(self, stage):
        m = self.ends[stage]
        d = self.L[:m] + np.bincount(self.flat[:self.ptr[m]], minlength=m)
        assert d.min() >= stage and d[self.products[stage]] == stage
        return d

    def upward(self, i, m):
        p = self.up.indptr
        a = self.up.indices[p[i]:p[i+1]]
        return a[:np.searchsorted(a, m)]

    def positive_above(self, d, ell):
        # Propagate actual positive vertex IDs down all reflection edges.
        # All covers occur, and every propagated ID is Bruhat-comparable.
        wit = np.where(d > ell, np.arange(len(d), dtype=np.int32), -1)
        for l in range(ell, 0, -1):
            ids = self.levels[l]
            ids = ids[:np.searchsorted(ids, len(d))]
            ids = ids[wit[ids] >= 0]
            if ids.size:
                wit[self.down[ids, :l].ravel()] = np.repeat(wit[ids], l)
        return wit

    def word(self, i):
        letters = []
        while i:
            letters.append(abc[self.letter[i]])
            i = self.parent[i]
        return "".join(letters)

    def subword(self, x, word):
        out = []
        for j, ch in enumerate(word, 1):
            s = abc.index(ch)
            if self.h[x, s] < 0:
                x = int(self.step[x, s])
                assert x >= 0
                out.append(j)
        assert x == 0
        return out

old = Ideal(p36 + "d")
base = {}
for n in range(4, 37):
    d0 = old.degrees(n+1)
    m0 = len(d0)
    assert old.maximal[old.products[n+1]]
    xs = np.flatnonzero(old.maximal[:m0] & (d0 == n+1))
    records = []
    for x in xs:
        up = old.upward(x, m0)
        pos = up[d0[up] > n+1]
        ok = old.maximal[pos]
        records.append((int(x), pos[ok], pos[~ok]))
    base[n] = (d0, records)
print("Baseline distinct (n,x) with q0=0:", sum(len(b[1]) for b in base.values()), flush=True)

total = Counter()
samples = {}
def test_cut_size(k):
    full = p36[:-k] + "d" + p36[-k:] + "d"
    g = Ideal(full)
    trans = g.index.lookup(old.h)
    assert np.all(trans >= 0)
    assert np.array_equal(old.L, g.L[trans])
    C = Counter()
    for n in range(max(4, k), 37):
        ell = n+2
        w = g.products[ell]
        C["cuts"] += 1
        if g.L[w] != ell:
            C["nonreduced"] += 1
            continue
        p = p36[-n:]
        displayed = p[:-k] + "d" + p[-k:] + "d"
        assert g.maximal[w] and g.subword(trans[old.products[n+1]], displayed)
        C["covers"] += 1
        d = g.degrees(ell)
        m = len(d)
        d0, records = base[n]
        old_ids = trans[:len(d0)]
        assert np.all(old_ids < m)
        A = d[old_ids] - d0
        assert A.min() >= 0
        in_old = np.zeros(m, bool)
        in_old[old_ids] = True
        wit = None
        for x0, oldgood, oldexcluded in records:
            C["trials"] += 1
            if A[x0] != 1:
                assert A[x0] > 1
                C["source_became_positive"] += 1
                continue
            x = int(trans[x0])
            assert d[x] == ell
            C["source_stayed_zero"] += 1
            if np.any((d0[oldgood] != n+2) | (A[oldgood] != 0)):
                C["old_eligible_still_positive"] += 1
                continue
            C["passed_both_filters"] += 1
            had = bool(len(oldgood))
            if had:
                C["neutralized_nonempty_old_list"] += 1
            good = g.upward(x, m)
            good = good[g.maximal[good]]
            positive = good[d[good] > ell]
            excluded_live = trans[oldexcluded[d[trans[oldexcluded]] > ell]]
            if len(excluded_live):
                C["excluded_survives_after_filters"] += 1
                if had:
                    C["excluded_survives_genuine_neutralization"] += 1
            if len(positive):
                C["rescued_after_filters"] += 1
                oldrescue = bool(in_old[positive].any())
                newrescue = bool((~in_old[positive]).any())
                C["rescue_" + ("both" if oldrescue and newrescue else
                              "old_zero_only" if oldrescue else "new_only")] += 1
                jump = int((g.L[positive] - g.L[x]).min())
                C["rescue_minjump_" + str(jump)] += 1
                if had:
                    C["genuine_neutralization_rescued"] += 1
                z = int(excluded_live[0] if len(excluded_live) else positive[0])
                category = ("excluded_survives_and_rescued" if had and len(excluded_live)
                            else "old_witnesses_replaced" if had else "new_positive_neighbor")
            else:
                C["no_eligible_positive"] += 1
                if len(excluded_live):
                    z = int(excluded_live[0])
                else:
                    if wit is None:
                        wit = g.positive_above(d, ell)
                    z = int(wit[x])
                if z >= 0:
                    category = "COUNTEREXAMPLE"
                    C[category] += 1
                else:
                    C["regular_above"] += 1
                    if had:
                        C["genuine_neutralization_regular"] += 1
                    category = "old_witnesses_lost_regular" if had else None
            if category and category not in samples:
                zw = g.word(z) if z >= 0 else None
                cert = dict(n=n, suffix_length=k, w0=p+"d", w1=displayed,
                            length_w1=ell, x=g.word(x), length_x=int(g.L[x]), degree_x=int(d[x]),
                            x_in_w1=g.subword(x, displayed),
                            old_eligible_positive=[(old.word(y), int(d0[y]), int(A[y]))
                                                   for y in oldgood],
                            surviving_old_excluded=[g.word(y) for y in excluded_live],
                            z=zw, degree_z=int(d[z]) if z >= 0 else None,
                            x_in_z=g.subword(x, zw) if z >= 0 else None,
                            z_in_w1=g.subword(z, displayed) if z >= 0 else None,
                            all_eligible=sorted((int(g.L[y]-g.L[x]), g.word(y), int(d[y]))
                                                for y in good))
                samples[category] = cert
                if category == "COUNTEREXAMPLE":
                    print(category, cert, flush=True)
    total.update(C)

for k in range(1, 37):
    test_cut_size(k)
    if k % 6 == 0:
        print("through suffix length", k, dict(sorted(total.items())),
              "seconds", round(monotonic()-clock, 1), flush=True)
assert total["cuts"] == sum(range(4, 37))
assert total["trials"] == total["source_became_positive"] + total["old_eligible_still_positive"] + total["passed_both_filters"]
assert total["passed_both_filters"] == total["rescued_after_filters"] + total["regular_above"] + total["COUNTEREXAMPLE"]
for category, cert in samples.items():
    print(category, cert)
```
