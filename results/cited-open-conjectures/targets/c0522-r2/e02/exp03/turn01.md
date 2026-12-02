```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction
import numpy as np

def table(n, f):
    return np.array([[f(x, y) for y in range(n)] for x in range(n)], dtype=np.int32)

def cyclic(n):
    return table(n, lambda x, y: (x + y) % n)

def direct(A, B):
    m = len(A)
    return table(m * len(B), lambda x, y: A[x % m, y % m] + m * B[x // m, y // m])

# Label a*s^i by a + |A|*i; s*a*s^{-1}=alpha(a), s^2=c.
def extension(A, alpha, c=0):
    m = len(A)
    def mul(x, y):
        i, a = divmod(x, m)
        j, b = divmod(y, m)
        return A[A[a, alpha(b) if i else b], c if i and j else 0] + m * (i ^ j)
    return table(2*m, mul)

C2, C4, C8 = map(cyclic, (2, 4, 8))
A = direct(C4, C2)  # a+4*b means (a mod 4,b mod 2)
E = direct(C2, C2)
neg = lambda t: (-t) % 4 + 4*(t//4)
groups = [
    ("C16", cyclic(16)), ("C8xC2", direct(C8, C2)),
    ("C4xC4", direct(C4, C4)), ("C4xC2xC2", direct(A, C2)),
    ("C2^4", direct(E, E)),
    ("D16", extension(C8, lambda a: -a % 8)),
    ("Q16", extension(C8, lambda a: -a % 8, 4)),
    ("SD16", extension(C8, lambda a: 3*a % 8)),
    ("M16", extension(C8, lambda a: 5*a % 8)),
    ("D8xC2", extension(A, neg)), ("Q8xC2", extension(A, neg, 2)),
    ("C4:C4(inversion)", extension(A, neg, 4)),
    ("A:C2(a->a*b,b->b)", extension(A, lambda t: t%4 + 4*((t//4 + t)%2))),
    ("A:C2(a->a,b->a^2*b)", extension(A, lambda t: (t%4 + 2*(t//4))%4 + 4*(t//4))),
    ("D20", extension(cyclic(10), lambda a: -a % 10)),
]

def group_data(T):
    n = len(T)
    v = np.arange(n)
    assert np.array_equal(T[0], v) and np.array_equal(T[:, 0], v)
    assert np.all(np.sort(T, axis=1) == v)
    assert np.all(T[T[:, :, None], v] == T[v[:, None, None], T[None, :, :]])
    orders = []
    for g in range(n):
        a, t = g, 1
        while a:
            a, t = T[a, g], t+1
        orders.append(t)
    gens, seen, steps = [], {0}, []
    while len(seen) < n:
        gens.append(min(set(range(n)) - seen))
        queue, seen, steps = [0], {0}, []
        for x in queue:
            for j, g in enumerate(gens):
                y = int(T[x, g])
                if y not in seen:
                    queue.append(y)
                    seen.add(y)
                    steps.append((x, j, y))
    sig = (tuple(sorted(orders)), int(np.all(T == T.T, axis=1).sum()))
    return T, orders, gens, steps, sig

def isomorphisms(src, dst):
    T, orders, gens, steps, _ = src
    U, other, _, _, _ = dst
    choices = [[i for i, t in enumerate(other) if t == orders[g]] for g in gens]
    images = np.array(list(it.product(*choices)), dtype=np.int32)
    f = np.zeros((len(images), len(T)), dtype=np.int32)
    for x, j, y in steps:
        f[:, y] = U[f[:, x], images[:, j]]
    ok = np.all(np.sort(f, axis=1) == np.arange(len(T)), axis=1)
    for j, g in enumerate(gens):
        ok &= np.all(f[:, T[:, g]] == U[f, images[:, j, None]], axis=1)
    return f[ok]

def elements(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]

def connection_orbits(n, inv, autos, bound):
    raw = [0]
    for g in range(1, n):
        if g <= inv[g]:
            part = (1 << g) | (1 << int(inv[g]))
            raw += [d | part for d in raw if (d | part).bit_count() <= bound]
    seen, reps = set(), []
    bits = 1 << autos
    for d in sorted(raw, key=lambda x: (x.bit_count(), x)):
        if d not in seen:
            orbit = np.zeros(len(autos), dtype=np.int32)
            for g in elements(d):
                orbit |= bits[:, g]
            orbit = set(map(int, np.unique(orbit)))
            assert d in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            reps.append((d, len(orbit)))
    assert seen == set(raw)
    return reps, len(raw)

def checker(T, inv):
    n, h = len(T), len(T)//2
    v = np.arange(n, dtype=np.int32)
    full = (1 << n)-1

    # Canonical subset mask under left translations only.
    def translated_masks(row):
        out = np.zeros(1, dtype=np.int32)
        for x in row:
            out = np.concatenate((out, out | (1 << int(x))))
        return out
    canon = np.arange(1 << n, dtype=np.int32).reshape(1 << h, 1 << h)
    for row in T:
        perm = translated_masks(row[h:])[:, None] | translated_masks(row[:h])
        np.minimum(canon, perm, out=canon)
    canon = canon.ravel()
    pop = np.zeros(1, dtype=np.uint8)
    for _ in range(n):
        pop = np.concatenate((pop, pop+1))

    idx = np.empty(1 << n, dtype=np.int32)
    idx[0] = 0
    layers = []
    for s in range(2, h+1, 2):
        masks = np.flatnonzero(pop == s).astype(np.int32)
        reps = masks[canon[masks] == masks]
        idx[reps] = np.arange(len(reps))
        V = np.nonzero((reps[:, None] >> v) & 1)[1].reshape(-1, s).astype(np.int32)
        x, y = V[:, :1], V[:, 1:]
        child = idx[canon[reps[:, None] ^ (1 << x) ^ (1 << y)]]
        layers.append((child, T[inv[x], y]))

    comp = idx[canon[full ^ reps]]
    weight = np.bincount(idx[canon[masks]], minlength=len(reps))
    assert weight.sum() == math.comb(n, h)
    left, right = np.triu_indices(h, 1)
    x, y = V[:, left], V[:, right]
    minus_pair = idx[canon[reps[:, None] ^ (1 << x) ^ (1 << y)]]
    diff = T[inv[x], y]
    tag = np.minimum(diff, inv[diff])
    max_forced = math.prod(range(1, h-2, 2))

    def test(D):
        edge = ((D >> v) & 1) == 0
        edge[0] = False
        classes = tuple(sorted({min(int(g), int(inv[g])) for g in v[edge]}))
        P = np.ones(1, dtype=np.int32)
        for child, d in layers:
            prev = P
            P = (prev[child] * edge[d]).sum(axis=1, dtype=np.int32)
        assert P.max() > 0
        if not D:
            assert np.all(P == math.prod(range(1, h, 2)))
        good = P > 0
        mismatch = int(weight[good != good[comp]].sum())
        bad = int(weight[~good].sum())
        witnesses = {}
        if not mismatch:
            rows = np.flatnonzero(good & good[comp] & (P <= max_forced))
            forced = edge[tag[rows]] & (P[rows, None] == prev[minus_pair[rows]])
            i, j = np.nonzero(forced)
            rs = rows[i]
            labels, first = np.unique(tag[rs, j], return_index=True)
            for g, pos in zip(labels, first):
                r, col = rs[pos], j[pos]
                a, b = V[r, left[col]], V[r, right[col]]
                if T[inv[a], b] != g:
                    a, b = b, a
                assert T[inv[a], b] == g
                S = tuple(sorted(map(int, T[inv[a], V[r]])))
                witnesses[int(g)] = (S, int(P[r]), int(prev[minus_pair[r, col]]), int(P[comp[r]]))
        return mismatch, bad, classes, witnesses
    return test

previous, best = [], {}
hist = {16: Counter(), 20: Counter()}
totals = {16: Counter(), 20: Counter()}
for name, T in groups:
    n, h = len(T), len(T)//2
    data = group_data(T)
    for old in previous:
        if data[-1] == old[-1]:
            assert not len(isomorphisms(data, old)), ("duplicate group", name)
    previous.append(data)
    autos = isomorphisms(data, data)
    inv = T.argmin(axis=1)
    ds, raw = connection_orbits(n, inv, autos, h-3)
    test = checker(T, inv)
    if name in ("D16", "D20"):
        m, bad, classes, cert = test(sum(1 << i for i in range(h+1, n)))
        assert m == 0 and bad == 1 << (h-1) and set(classes) == set(cert)
        print("control", name, "unmatchable halves", bad, "coverage", (len(cert), len(classes)), flush=True)
    ext = ext_raw = minimal = partial = 0
    local = None
    for d, multiplicity in ds:
        mismatch, bad, classes, cert = test(d)
        if mismatch:
            continue
        ext += 1
        ext_raw += multiplicity
        w, t = len(cert), len(classes)
        hist[n][w, t] += 1
        partial += int(w > 0)
        if w == t:
            minimal += 1
            if minimal == 1:
                print("HIT", name, "D", elements(d), "degree", n-1-d.bit_count(),
                      "mismatch", mismatch, "g:(S,P(S),P(S-ends),P(Sc))", cert, flush=True)
        score = (Fraction(w, t), w)
        if local is None or score > local[0]:
            local = (score, elements(d), w, t)
        if n not in best or score > best[n][0]:
            best[n] = (score, name, elements(d), w, t, bad, classes, cert)
    totals[n].update(raw=raw, orbits=len(ds), extendable=ext, extendable_raw=ext_raw,
                     with_witness=partial, minimal=minimal)
    print(name, "|Aut|", len(autos), "raw/orbits/ext/with_witness/minimal",
          (raw, len(ds), ext, partial, minimal), "best D,w,t", local[1:], flush=True)

for n in (16, 20):
    print("TOTAL", n, dict(totals[n]))
    print("COVERAGE", n, "(witnessed,total):number of extendable representatives", sorted(hist[n].items()))
    print("BEST", n, "(group,D,w,t,unmatchable halves,classes,certificates)", best[n][1:])
```
