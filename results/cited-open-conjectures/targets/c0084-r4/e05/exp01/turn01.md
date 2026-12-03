```python
import numpy as np
from collections import Counter
from functools import lru_cache

class Group:
    def __init__(self, identity, step, alphabet, simple_classes):
        self.alphabet = alphabet
        r = len(alphabet)
        keys, ids = [identity], {identity: 0}
        parent, last, length, rows = [0], [0], [0], []
        for i, v in enumerate(keys):
            row = []
            for s in range(r):
                u = step(v, s)
                j = ids.get(u)
                if j is None:
                    j = ids[u] = len(keys)
                    keys.append(u)
                    parent.append(i)
                    last.append(s)
                    length.append(length[i] + 1)
                row.append(j)
            rows.append(row)
        self.keys = keys
        self.R = R = np.asarray(rows, dtype=np.int32)
        self.parent = p = np.asarray(parent, dtype=np.int32)
        self.last = a = np.asarray(last, dtype=np.int32)
        self.length = L = np.asarray(length, dtype=np.int16)
        self.n = n = len(keys)
        self.layers = [np.flatnonzero(L == h) for h in range(int(L.max()) + 1)]
        self.desc = ((L[R] < L[:, None]) @ (1 << np.arange(r))).astype(np.int16)

        # Left simple multiplication: s*(v*i) = (s*v)*i.
        left = np.empty_like(R)
        left[0] = R[0]
        for layer in self.layers[1:]:
            left[layer] = R[left[p[layer]], a[layer, None]]

        # Close simple reflections under conjugation, retaining their full
        # left actions and the conjugacy class of the originating generator.
        actions = [left[:, s].copy() for s in range(r)]
        cls = list(simple_classes)
        seen = {int(act[0]): i for i, act in enumerate(actions)}
        for j, act in enumerate(actions):
            for s in range(r):
                ls = left[:, s]
                tid = int(ls[act[ls[0]]])
                if tid not in seen:
                    seen[tid] = len(actions)
                    actions.append(ls[act[ls]])
                    cls.append(cls[j])
                else:
                    assert cls[seen[tid]] == cls[j]
        self.cls = np.array(cls)
        self.nb = nb = np.stack(actions, axis=1)
        assert np.all((L[nb] < L[:, None]).sum(axis=1) == L)
        cover = L[nb] == L[:, None] - 1
        self.down = np.sort(np.where(cover, nb, n), axis=1)[:, :int(cover.sum(1).max())].copy()

    def word(self, v):
        out = []
        while v:
            out.append(self.alphabet[self.last[v]])
            v = self.parent[v]
        return ''.join(reversed(out)) or '1'

    def degrees(self, ideal, w):
        v = np.flatnonzero(ideal)
        d = np.full(self.n, -1, dtype=np.int16)
        d[v] = ideal[self.nb[v]].sum(axis=1)
        assert d[w] == self.length[w] and np.all(d[v] >= d[w])
        return d

    def below_positive(self, positive):
        # Propagate down every ambient Bruhat cover; n is padding.
        reach = np.r_[positive, False]
        for layer in self.layers[:0:-1]:
            active = layer[reach[layer]]
            if active.size:
                reach[self.down[active]] = True
        return reach[:-1]

    def eligible(self, x, w, d):
        y = self.nb[x]
        k = self.desc[x] & self.desc[w]
        return ((self.length[y] > self.length[x, None]) &
                (d[y] >= 0) & ((self.desc[y] & k[:, None]) == k[:, None]))

edges = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
def e_step(v, s):
    # v consists of the simple-coroot pairings of w^{-1} rho.
    u = list(v)
    u[s] = -v[s]
    for j in edges[s]:
        u[j] += v[s]
    return tuple(u)

E = Group((1,)*6, e_step, 'abcdef', [0]*6)
expansion = ((0, 4), (1, 3), (2,), (5,))
def f_step(v, s):
    for j in expansion[s]:
        v = int(E.R[v, j])
    return v

F = Group(0, f_step, 'ABCD', [0, 0, 1, 1])
emb = np.asarray(F.keys, dtype=np.int32)
fixed = np.zeros(E.n, dtype=bool)
fixed[emb] = True
assert (E.n, E.nb.shape[1], E.length.max()) == (51840, 36, 36)
assert (F.n, F.nb.shape[1], F.length.max()) == (1152, 24, 24)
assert np.bincount(F.cls).tolist() == [12, 12]
assert np.all(E.length[emb[1:]] - E.length[emb[F.parent[1:]]] ==
              np.array([len(q) for q in expansion])[F.last[1:]])

def ideal_lookup(g, letters):
    @lru_cache(None)
    def ideal(w):
        if not w:
            b = np.zeros(g.n, dtype=bool)
            b[0] = True
            return b
        b = ideal(int(F.parent[w]))
        for s in letters[F.last[w]]:
            b = b | b[g.R[:, s]]
        return b
    return ideal

FI = ideal_lookup(F, tuple((s,) for s in range(4)))
EI = ideal_lookup(E, expansion)

# 0=incomparable, 1=positive bottom, 2=zero without witness,
# 3=only A/B detectors, 4=only C/D, 5=both, 6=witness but no detector.
fkind = np.zeros((F.n, F.n), dtype=np.uint8)
fhist, ehist, edet, cross = Counter(), Counter(), Counter(), Counter()
f_failure = None
for w in range(F.n):
    b = FI(w)
    d = F.degrees(b, w)
    L = F.length[w]
    pos = d > L
    reach = F.below_positive(pos)
    row = fkind[w]
    row[pos] = 1
    row[(d == L) & ~reach] = 2
    x = np.flatnonzero((d == L) & reach)
    det = F.eligible(x, w, d) & pos[F.nb[x]]
    p = det[:, F.cls == 0].any(1)
    s = det[:, F.cls == 1].any(1)
    row[x] = np.select([p & ~s, s & ~p, p & s], [3, 4, 5], default=6)
    if f_failure is None and np.any(~(p | s)):
        f_failure = (int(x[np.flatnonzero(~(p | s))[0]]), w)
    assert np.array_equal(row != 0, b)
    fhist.update({i: int(c) for i, c in enumerate(np.bincount(row[b], minlength=7)) if c})
assert fhist[3] == fhist[4]
print("F4 comparable pairs by kind (1..6 as in code):", sorted(fhist.items()), flush=True)

best = {}
def keep(name, score, xf, wf):
    if name not in best or score < best[name][0]:
        best[name] = (score, int(xf), int(wf))

# Process tops with oriented priority pairs first, then all remaining tops.
order = sorted(range(F.n), key=lambda w: (not np.any(fkind[w] == 3), int(E.length[emb[w]]), w))
for wf in order:
    w = emb[wf]
    b = EI(wf)
    assert np.array_equal(b[emb], FI(wf))
    d = E.degrees(b, w)
    L = int(E.length[w])
    pos = d > L
    reach = E.below_positive(pos)
    fixedreach = F.below_positive(pos[emb])
    row = fkind[wf]
    zero = d[emb] == L
    active = np.flatnonzero(zero & reach[emb])
    x = emb[active]
    det = E.eligible(x, w, d) & pos[E.nb[x]]
    nd = det.sum(1)
    nfixed = (det & fixed[E.nb[x]]).sum(1)
    for name, mask in [('all', row != 0), ('priority_AB', row == 3)]:
        ehist[name, 'comparable'] += int(mask.sum())
        ehist[name, 'positive bottom'] += int((mask & pos[emb]).sum())
        ehist[name, 'zero, no witness'] += int((mask & zero & ~reach[emb]).sum())
        m = mask[active]
        ehist[name, 'zero, witness'] += int(m.sum())
        ehist[name, 'zero, witness, none fixed above'] += int((m & ~fixedreach[active]).sum())
        ehist[name, 'zero, witness, no detector'] += int((m & (nd == 0)).sum())
        ehist[name, 'zero, witness, detectors but none fixed'] += int((m & (nd > 0) & (nfixed == 0)).sum())
        edet.update({(name, int(k)): int(v) for k, v in zip(*np.unique(nd[m], return_counts=True))})
    for k in range(1, 7):
        m = row == k
        if m.any():
            cross[k, 'pos'] += int((m & pos[emb]).sum())
            cross[k, 'noW'] += int((m & zero & ~reach[emb]).sum())
            cross[k, 'W'] += int((m & zero & reach[emb]).sum())
    for i, xf in enumerate(active):
        k = int(E.desc[x[i]] & E.desc[w])
        score = (k == 0, int(nd[i]) != 1, bool(nfixed[i]), L, int(E.length[x[i]]), int(xf), wf)
        keep('ambient near miss', score, xf, wf)
        if row[xf] == 3:
            keep('priority near miss', score, xf, wf)
        if nd[i] == 0:
            keep('COUNTEREXAMPLE', (L, int(E.length[x[i]]), int(xf), wf), xf, wf)
    for xf in np.flatnonzero(row == 3):
        keep('priority fallback', (not zero[xf], L, int(E.length[emb[xf]]), int(xf), wf), xf, wf)

print("E6:", sorted(ehist.items()))
print("Detector-count histograms among zero bottoms with a witness:", sorted(edet.items()))
print("F4 kind -> E6 (positive bottom, zero without witness, zero with witness):",
      {k: tuple(cross[k, j] for j in ('pos', 'noW', 'W')) for k in sorted(fhist)})

def certificate(g, x, w, ideal, isfixed):
    d = g.degrees(ideal, w)
    L = int(g.length[w])
    pos = d > L
    reach = g.below_positive(pos)
    k = int(g.desc[x] & g.desc[w])
    def info(v):
        return (g.word(v), int(g.length[v]), int(d[v]), bool(isfixed[v]))
    print("x,w (word,length,degree,fixed):", info(x), info(w),
          "K:", ''.join(c for i, c in enumerate(g.alphabet) if k >> i & 1) or '{}')
    if reach[x]:
        z = x
        path = [g.word(z)]
        while not pos[z]:
            y = g.nb[z]
            y = y[(g.length[y] == g.length[z] + 1) & reach[y]]
            assert y.size
            z = int(y[0])
            path.append(g.word(z))
        print("positive witness:", info(z), "cover chain:", path)
    mask = g.eligible(np.array([x]), w, d)[0]
    print("ALL eligible upward neighbors (left t, endpoint):",
          [(g.word(g.nb[0, j]), info(g.nb[x, j])) for j in np.flatnonzero(mask)])
    return g.nb[x, mask & pos[g.nb[x]]]

if f_failure is not None:
    xf, wf = f_failure
    print("F4 COUNTEREXAMPLE")
    certificate(F, xf, wf, FI(wf), np.ones(F.n, bool))

names = ['COUNTEREXAMPLE', 'priority near miss' if 'priority near miss' in best else 'priority fallback',
         'ambient near miss']
printed = set()
for name in names:
    if name not in best:
        continue
    _, xf, wf = best[name]
    if (xf, wf) in printed:
        continue
    printed.add((xf, wf))
    print(name, "A=ae, B=bd, C=c, D=f; F4 kind", fkind[wf, xf])
    old = certificate(F, xf, wf, FI(wf), np.ones(F.n, bool))
    certificate(E, emb[xf], emb[wf], EI(wf), fixed)
    d = E.degrees(EI(wf), emb[wf])
    print("lifted F4 detectors (folded word,E6 word,E6 length,E6 degree,adjacent to lifted x):",
          [(F.word(v), E.word(emb[v]), int(E.length[emb[v]]), int(d[emb[v]]),
            bool(np.any(E.nb[emb[xf]] == emb[v]))) for v in old])
```
