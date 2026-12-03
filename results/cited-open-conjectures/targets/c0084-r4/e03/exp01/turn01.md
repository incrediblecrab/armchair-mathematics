```python
import numpy as np
from collections import Counter

# Paper numbering: chain 1-2-3-4-5-6-7, with 8 attached to 3.
adj = [[] for _ in range(8)]
for a, b in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]:
    adj[a].append(b)
    adj[b].append(a)
C = 2*np.eye(8, dtype=np.int32)
for i in range(8):
    C[i, adj[i]] = -1

def simple(v, i):  # fundamental-weight coordinates
    k = v[i]
    if not k:
        return v
    z = list(v)
    z[i] = -k
    for j in adj[i]:
        z[j] += k
    return tuple(z)

# Build all positive roots in simple-root coordinates and a conjugation
# recipe for each corresponding left reflection.
roots = [tuple(int(i == j) for j in range(8)) for i in range(8)]
recipe = [(i, -1) for i in range(8)]
seen = set(roots)
for p, r in enumerate(roots):
    for i in range(8):
        if 2*r[i] - sum(r[j] for j in adj[i]) == -1:
            z = list(r)
            z[i] += 1
            z = tuple(z)
            if z not in seen:
                roots.append(z)
                seen.add(z)
                recipe.append((i, p))
B = np.array(roots, dtype=np.int32)
A = B @ C
assert len(B) == 120
root_of = {tuple(sign*a): tuple(int(v) for v in sign*b)
           for a, b in zip(A, B) for sign in (-1, 1)}

class Quotient:
    def __init__(self, omitted, expected, hlen):
        self.hlen = hlen
        lam = tuple(int(i in omitted) for i in range(8))
        self.v = [lam]
        ix = {lam: 0}
        self.parent, self.step = [-1], [-1]
        dist, reg, rows = [0], [(1,)*8], []
        for p, v in enumerate(self.v):
            row = []
            for i in range(8):
                z = simple(v, i)
                q = ix.get(z)
                if q is None:
                    q = len(self.v)
                    ix[z] = q
                    self.v.append(z)
                    self.parent.append(p)
                    self.step.append(i)
                    dist.append(dist[p]+1)
                    reg.append(simple(reg[p], i))
                row.append(q)
            rows.append(row)
        assert len(self.v) == expected and max(dist) == 120-hlen
        self.n = expected
        self.S = np.array(rows, dtype=np.int32)
        self.d = np.array(dist, dtype=np.int32)
        self.reg = np.array(reg, dtype=np.int32)  # u_v rho, rho regular
        self.opp = np.array([ix[tuple(-a for a in v)] for v in self.v])
        assert np.all(self.d + self.d[self.opp] == 120-hlen)
        cols = []
        for i, p in recipe:
            s = self.S[:, i]
            cols.append(s if p < 0 else s[cols[p][s]])
        self.R = np.column_stack(cols)
        ids = np.arange(self.n)
        assert all(np.array_equal(col[col], ids) for col in cols)
        assert np.all((self.R == ids[:, None]).sum(axis=1) == hlen)
        self.ideals, self.filters, self.edges = {}, {}, {}

    def word(self, x):
        out = []
        while x:
            out.append(self.step[x])
            x = self.parent[x]
        return out

    def ideal(self, w):
        if w not in self.ideals:
            I = np.zeros(self.n, dtype=bool)
            I[0] = True
            for i in reversed(self.word(w)):
                I |= I[self.S[:, i]]
            assert I[w] and self.d[I].max() == self.d[w]
            self.ideals[w] = I
        return self.ideals[w]

    def upper(self, x):
        # Left w0 acts by negation and reverses quotient Bruhat order.
        if x not in self.filters:
            self.filters[x] = self.ideal(self.opp[x])[self.opp]
        return self.filters[x]

    def data(self, w):
        I = self.ideal(w)
        L = int(self.d[w]) + self.hlen
        D = I[self.R].sum(axis=1, dtype=np.int32)
        assert D[w] == L and np.all(D[I] >= L)
        return I, L, D, I & (D > L)

    def upward(self, x):
        if x not in self.edges:
            z = self.R[x]
            reflected = self.reg[x] - (B @ self.reg[x])[:, None]*A
            # t u_x h = u_z h iff t u_x rho = u_z rho.
            exact = np.all(reflected == self.reg[z], axis=1)
            self.edges[x] = np.flatnonzero(exact & (self.d[z] > self.d[x]))
        return self.edges[x]

old = Quotient({6}, 240, 63)
cases, raw_counts = [], []
comparable = zero = 0
for w in range(old.n):
    I, L, D, P = old.data(w)
    comparable += int(I.sum())
    xs = np.flatnonzero(I & (D == L))
    zero += len(xs)
    for x in xs:
        if not np.any(P & old.upper(x)):
            continue
        row = old.R[x]
        raw_counts.append(int(np.count_nonzero(P[row] & (old.d[row] > old.d[x]))))
        ne = row[old.upward(x)]
        surv = ne[P[ne]]
        assert len(surv) == 1
        cases.append((int(x), w, int(surv[0])))
print("E7 baseline:", comparable, zero, len(cases), sorted(raw_counts), flush=True)
assert (comparable, zero, len(cases)) == (25570, 5845, 8)
assert sorted(raw_counts) == [8,12,12,16,20,20,32,56]

fine = Quotient({5,6}, 13440, 36)
proj = np.zeros(fine.n, dtype=np.int32)
for x in range(1, fine.n):
    proj[x] = old.S[proj[fine.parent[x]], fine.step[x]]
assert np.all(proj[fine.S] == old.S[proj])
assert np.all(np.bincount(proj) == 56)
assert np.all(proj[fine.R] == old.R[proj])
fibers = [np.flatnonzero(proj == x) for x in range(old.n)]

def digits(word):
    return ''.join(str(i+1) for i in word)

hsteps, hr = [], (1,)*8
while True:
    i = next((i for i in (0,1,2,3,4,7) if hr[i] > 0), None)
    if i is None:
        break
    hsteps.append(i)
    hr = simple(hr, i)
hword = digits(hsteps[::-1])
assert len(hword) == fine.hlen

def certificate(x, w, witness, D, eligible):
    return {
        "x,w,witness (full reduced word,length,degree)": [
            (digits(fine.word(v))+hword, int(fine.d[v])+36, int(D[v]))
            for v in (x, w, witness)],
        "all eligible (left root,length,degree)": [
            (roots[t], int(fine.d[fine.R[x,t]])+36, int(D[fine.R[x,t]]))
            for t in eligible],
    }

totals, histogram = Counter(), Counter()
near, near_score = None, None
for case, (ox, ow, os) in enumerate(cases, 1):
    count, hist = Counter(), Counter()
    for w in fibers[ow]:
        I, L, D, P = fine.data(w)
        xs = fibers[ox]
        count["tested"] += len(xs)
        assert all(bool(I[x]) == bool(fine.upper(x)[w]) for x in xs)
        xs = xs[I[xs]]
        count["comparable"] += len(xs)
        xs = xs[D[xs] == L]
        count["zero"] += len(xs)
        for x in xs:
            wit = np.flatnonzero(P & fine.upper(x))
            if not len(wit):
                continue
            count["witness"] += 1
            ts = fine.upward(x)
            ts = ts[I[fine.R[x,ts]]]
            zs = fine.R[x,ts]
            good = zs[P[zs]]
            hist[len(good)] += 1
            if not len(good):
                count["failed"] += 1
                print("COUNTEREXAMPLE case", case,
                      certificate(x, w, wit[0], D, ts), flush=True)
                continue
            lost_old = not np.any(proj[good] == os)
            count["only_other_projection"] += int(lost_old)
            outside = wit[~np.isin(wit, zs)]
            score = (int(lost_old), int(len(outside) > 0), -len(good), -len(zs))
            if near_score is None or score > near_score:
                near_score = score
                near = (case, bool(lost_old), certificate(
                    x, w, outside[0] if len(outside) else wit[0], D, ts))
    totals.update(count)
    histogram.update(hist)
    print("case", case, "old endpoint roots", root_of[old.v[ox]], root_of[old.v[ow]],
          "counts", dict(count), "positive eligible histogram", dict(sorted(hist.items())),
          flush=True)
print("TOTAL", dict(totals), "failures", totals["failed"],
      "positive eligible histogram", dict(sorted(histogram.items())))
assert totals["tested"] == 25088 and sum(histogram.values()) == totals["witness"]
if not totals["failed"]:
    print("Near miss (case, old survivor fiber has no positive eligible neighbor, certificate):", near)
```
