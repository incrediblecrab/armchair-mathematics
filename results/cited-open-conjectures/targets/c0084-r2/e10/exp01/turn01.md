```python
from collections import Counter
import numpy as np

# Index g by the Dynkin labels of g^{-1}rho. Applying s_i to those
# labels therefore gives right multiplication g -> g s_i.
adj = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
rho = (1,) * 6
states, index = [rho], {rho: 0}
ep, es, el, rows = [-1], [-1], [0], []
for g, v in enumerate(states):
    row = []
    for i, nbr in enumerate(adj):
        u = list(v)
        u[i] = -v[i]
        for j in nbr:
            u[j] += v[i]
        u = tuple(u)
        h = index.get(u)
        if h is None:
            h = index[u] = len(states)
            states.append(u)
            ep.append(g)
            es.append(i)
            el.append(el[g] + 1)
        row.append(h)
    rows.append(row)
ER = np.asarray(rows, dtype=np.int32)
del states, index, rows
ep, es, el = (np.asarray(a, dtype=np.int32) for a in (ep, es, el))
ne = len(el)
assert (ne, int(el.max())) == (51840, 36)
Eall = np.arange(ne, dtype=np.int32)
EL = np.empty_like(ER)
EL[0] = ER[0]
for level in range(1, 37):
    u = np.flatnonzero(el == level)
    EL[u] = ER[EL[ep[u]], es[u][:, None]]
for i in range(6):
    assert np.array_equal(EL[EL[:, i], i], Eall)

def letters(g, parent, last):
    out = []
    while g:
        out.append(int(last[g]))
        g = parent[g]
    return out[::-1]

def ew(g):
    return "".join(str(i + 1) for i in letters(g, ep, es)) or "e"

blocks = ((0, 4), (1, 3), (2,), (5,))
emb, fi = [0], {0: 0}
fp, fs, fl, support, rows = [-1], [-1], [0], [0], []
for x, g in enumerate(emb):
    row = []
    for i, block in enumerate(blocks):
        h = g
        for j in block:
            h = int(ER[h, j])
        y = fi.get(h)
        if y is None:
            y = fi[h] = len(emb)
            emb.append(h)
            fp.append(x)
            fs.append(i)
            fl.append(fl[x] + 1)
            support.append(support[x] | (1 << i))
            assert el[h] == el[g] + len(block)
        row.append(y)
    rows.append(row)
FR = np.asarray(rows, dtype=np.int32)
emb, fl, support = (np.asarray(a, dtype=np.int32) for a in (emb, fl, support))
nf = len(emb)
assert (nf, int(fl.max())) == (1152, 24)
toF = np.full(ne, -1, dtype=np.int32)
toF[emb] = np.arange(nf)
names = "abcd"

def fw(x):
    return "".join(names[i] for i in letters(x, fp, fs)) or "e"

def evalword(table, word):
    g = 0
    for i in word:
        g = int(table[g, i])
    return g

# The subword recurrence on a reduced expression, independently in F4 and E6.
F = np.zeros((nf, nf), dtype=bool)
F[0, 0] = True
EI = np.empty((nf, (ne + 7) // 8), dtype=np.uint8)
EI[0] = np.packbits(Eall == 0)

def ambient_ideal(w):
    return np.unpackbits(EI[w], count=ne).view(bool)

for w in range(1, nf):
    p, i = fp[w], fs[w]
    F[w] = F[p] | F[p, FR[:, i]]
    m = ambient_ideal(p)
    for j in blocks[i]:
        m |= m[ER[:, j]]
    EI[w] = np.packbits(m)
    assert np.array_equal(m[emb], F[w])

# Conjugate the four simple labels, keeping the E6 factors distinct.
labels = [tuple(sorted(int(ER[0, j]) for j in b)) for b in blocks]
seen = set(labels)
for lab in labels:
    for block in blocks:
        res = []
        for t in lab:
            h = t
            for j in block:
                h = EL[ER[h, j], j]
            res.append(int(h))
        new = tuple(sorted(res))
        if new not in seen:
            seen.add(new)
            labels.append(new)
assert Counter(map(len, labels)) == {1: 12, 2: 12}
roots = sorted({t for lab in labels for t in lab})
assert len(roots) == 36
ri = {t: i for i, t in enumerate(roots)}
ET = np.empty((36, ne), dtype=np.int32)
for t in roots:
    h = Eall
    for j in reversed(letters(t, ep, es)):
        h = EL[h, j]
    assert h[0] == t
    ET[ri[t]] = h

N = np.empty((nf, 24), dtype=np.int32)
paircols, aa, bb = [], [], []
for k, lab in enumerate(labels):
    t = ri[lab[0]]
    h = ET[t, emb]
    if len(lab) == 2:
        u = ri[lab[1]]
        a, b = h, ET[u, emb]
        h = ET[t, b]
        assert np.array_equal(h, ET[u, a])
        paircols.append(k)
        aa.append(a)
        bb.append(b)
    N[:, k] = toF[h]
A, B = np.asarray(aa).T, np.asarray(bb).T
assert np.all(N >= 0) and len(set(N[0])) == 24
assert np.array_equal((fl[N] < fl[:, None]).sum(axis=1), fl)
down1x, down1k = np.nonzero(fl[N] == fl[:, None] - 1)
down1y = N[down1x, down1k]
coverlevels = [(down1x[fl[down1x] == l], down1y[fl[down1x] == l])
               for l in range(24, 0, -1)]
desc = ((fl[FR] < fl[:, None]) * (1 << np.arange(4))).sum(axis=1)
Fids = np.arange(nf, dtype=np.int32)

seed = evalword(FR, (1, 2, 1))
em = ambient_ideal(seed)
seedchecks = [bool(em[evalword(ER, (2, i, 2))]) for i in (1, 3)]
seedchecks.append(bool(F[seed, evalword(FR, (2, 1, 2))]))
seeddeg = F[seed][N].sum(axis=1)[F[seed]].tolist()
assert seedchecks == [True, True, False] and seeddeg == [3] * 6
print("seed bcb: [323,343,folded cbc] membership =", seedchecks,
      "folded degrees =", seeddeg)

stats, det_hist, jump_hist, hidden_hist = Counter(), Counter(), Counter(), Counter()
sample = bad = best = None
for w in np.flatnonzero(support == 15):
    inside, em = F[w], ambient_ideal(w)
    L = int(fl[w])
    degree = inside[N].sum(axis=1)
    flat = inside & (degree == L)
    pos = inside & (degree > L)
    assert np.all(degree[inside] >= L)

    # Propagate actual witness IDs over covers; no descent restriction on z.
    witness = np.where(pos, Fids, -1)
    for hi, lo in coverlevels:
        np.maximum.at(witness, lo, witness[hi])
    critical = flat & (witness >= 0)
    X = np.flatnonzero(critical)
    assert np.array_equal(witness >= 0, F[pos].any(axis=0))

    single1, single2 = em[A], em[B]
    product = inside[N[:, paircols]]
    assert np.array_equal(single1, single2)
    hidden = inside[:, None] & single1 & single2 & ~product
    assert np.all((~hidden) | ((el[A] > el[emb, None]) &
                               (el[B] > el[emb, None]) &
                               (fl[N[:, paircols]] > fl[:, None])))
    has_hidden = hidden.any(axis=1)
    stats.update(tops=1, comparable=int(inside.sum()), flat=int(flat.sum()),
                 critical=len(X), critical_tops=int(bool(len(X))),
                 hidden_comparable=int(has_hidden.sum()),
                 hidden_flat=int((has_hidden & flat).sum()),
                 hidden_critical=int((has_hidden & critical).sum()),
                 hidden_label_incidences_critical=int(hidden[X].sum()))
    if not len(X):
        continue
    K = desc[X] & desc[w]
    Y = N[X]
    eligible = inside[Y] & (fl[Y] > fl[X, None]) & ((desc[Y] & K[:, None]) == K[:, None])
    det = eligible & pos[Y]
    count = det.sum(axis=1)
    jump = np.where(det, fl[Y] - fl[X, None], 100).min(axis=1)
    det_hist.update(map(int, count))
    jump_hist.update("none" if j == 100 else int(j) for j in jump)
    hidden_hist.update(map(int, count[has_hidden[X]]))
    stats.update(critical_nonempty_K=int((K != 0).sum()),
                 failures=int((count == 0).sum()))

    for r, x in enumerate(X):
        hs = np.flatnonzero(hidden[x])
        ambient_flat = ambient_positive_factors = False
        ambient_degrees = []
        if len(hs):
            dxE = int(em[ET[:, emb[x]]].sum())
            da = em[ET[:, A[x, hs]]].sum(axis=0)
            db = em[ET[:, B[x, hs]]].sum(axis=0)
            assert np.array_equal(da, db)
            ambient_flat = dxE == el[emb[w]]
            ambient_positive_factors = bool(np.any(da > el[emb[w]]))
            ambient_degrees = da.tolist()
            stats.update(hidden_critical_ambient_flat=int(ambient_flat),
                         hidden_critical_positive_factors=int(ambient_positive_factors),
                         hidden_critical_ambient_flat_and_positive_factors=
                         int(ambient_flat and ambient_positive_factors))
        key = (bool(len(hs)), bool(K[r]), ambient_positive_factors, jump[r] > 1,
               count[r] == 1, ambient_flat, -L, -int(eligible[r].sum()))
        want_bad = count[r] == 0 and bad is None
        if not want_bad and best is not None and key <= best:
            continue
        z = int(witness[x])
        assert F[z, x] and inside[z] and degree[z] > L
        record = dict(x=fw(x), w=fw(w), K="".join(names[i] for i in range(4) if K[r] & (1 << i)),
                      L=L, ideal_size=int(inside.sum()), dx=int(degree[x]),
                      z=fw(z), dz=int(degree[z]),
                      eligible_y_length_degree=[(fw(y), int(fl[y]), int(degree[y]))
                                                for y in Y[r, eligible[r]]])
        if len(hs):
            record.update(ambient_L=int(el[emb[w]]), ambient_dx=dxE,
                          hidden_E_labels_F_product_endpoint_ambient_factor_degree=[
                              (ew(labels[paircols[h]][0]), ew(labels[paircols[h]][1]),
                               fw(N[x, paircols[h]]), d)
                              for h, d in zip(hs, ambient_degrees)])
        if want_bad:
            bad = record
        if best is None or key > best:
            best, sample = key, record

print("counts:", dict(stats))
print("critical pairs by number of positive K-eligible neighbors:", sorted(det_hist.items()))
print("critical pairs by shortest positive K-eligible jump:", dict(jump_hist))
print("hidden critical pairs by number of positive K-eligible neighbors:", sorted(hidden_hist.items()))
print("counterexample:", bad)
print("illustrative critical pair (a=15,b=24,c=3,d=6):", sample)
```
