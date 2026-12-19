```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

def insertions(base, k):
    rows = [tuple(a + k * ((a >= 4) - (a <= -4)) for a in base)]
    for v in range(4, 4 + k):
        rows = [r[:i] + (v,) + r[i:] for r in rows for i in range(len(r) + 1)]
    return rows

def run(k):
    n = 5 + k
    X = insertions((3, 2, 1, -4, -5), k)
    W = insertions((-2, -4, 1, -3, -5), k)
    perms = list(permutations(range(1, n + 1)))
    rank = {p: i for i, p in enumerate(perms)}
    P = np.array(perms, dtype=np.int16)
    B = 1 << (n - 1)
    masks = np.arange(B, dtype=np.int32)
    full = masks + B * np.array([int(m).bit_count() % 2 for m in masks], dtype=np.int32)
    neg = (full[:, None] >> np.arange(n)) & 1
    N = len(P) * B

    def enc(a):
        return rank[tuple(map(abs, a))] * B + sum((a[i] < 0) << i for i in range(n - 1))

    def dec(v):
        p, m = divmod(int(v), B)
        return tuple(-a if neg[m, i] else a for i, a in enumerate(perms[p]))

    # Right reflections enumerate the same endpoints as left reflections.
    # A label (i,j,h) swaps positions i,j and negates both entries if h=1.
    refs = {}
    length = np.zeros((len(P), B), dtype=np.int16)
    for i, j in combinations(range(n), 2):
        increasing = P[:, i] < P[:, j]
        length += np.where(increasing[:, None], 2 * neg[None, :, i], 1).astype(np.int16)
        def swapped(p):
            a = list(p)
            a[i], a[j] = a[j], a[i]
            return tuple(a)
        pr = np.array([rank[swapped(p)] * B for p in perms], dtype=np.int32)
        for h in (0, 1):
            flip = (((full >> i) ^ (full >> j)) & 1) ^ h
            mt = (full ^ (flip * ((1 << i) | (1 << j)))) & (B - 1)
            refs[i, j, h] = (pr, mt)
    length = length.ravel()
    simple = []
    desc = np.zeros(N, dtype=np.uint8)
    for s, key in enumerate([(i, i+1, 0) for i in range(n-1)] + [(n-2, n-1, 1)]):
        pr, mt = refs[key]
        col = (pr[:, None] + mt[None, :]).ravel()
        simple.append(col)
        desc |= ((length[col] < length).astype(np.uint8) << s)
    assert np.count_nonzero(desc == 0) == 1
    assert int(length.max()) == len(refs) == n * (n - 1)
    longest = int(length.argmax())
    w0 = dec(longest)

    def subwords(u, start=0):
        word = []
        while u:
            d = int(desc[u])
            s = (d & -d).bit_length() - 1
            word.append(s)
            u = int(simple[s][u])
        I = np.zeros(N, dtype=bool)
        I[start] = True
        for s in reversed(word):
            I[simple[s][np.flatnonzero(I)]] = True
        return I

    upper_cache = {}
    def upper(x):
        if x not in upper_cache:
            a = dec(x)
            w0x = tuple(w0[abs(t)-1] * (1 if t > 0 else -1) for t in a)
            upper_cache[x] = subwords(enc(w0x), longest)
            assert upper_cache[x][x]
        return upper_cache[x]

    def neighbors(x):
        p, m = divmod(x, B)
        return np.array([pr[p] + mt[m] for pr, mt in refs.values()], dtype=np.int32)

    def split(a):
        b = 4 + k
        return tuple((1 if v > 0 else -1) *
                     (b if abs(v) == 3 else 3 if abs(v) == b else abs(v)) for v in a)

    def nodes(mask):
        return tuple(i+1 for i in range(n) if int(mask) & (1 << i))

    C, split_zero, survivors = Counter(), Counter(), Counter()
    best = candidate = None
    frontlast = None
    for w in W:
        wi = enc(w)
        L = int(length[wi])
        I = subwords(wi)
        ids = np.flatnonzero(I)
        p, m = np.divmod(ids, B)
        degree = np.zeros(N, dtype=np.int16)
        for pr, mt in refs.values():
            degree[ids] += I[pr[p] + mt[m]]
        assert degree[wi] == L and degree[ids].min() == L
        for a in X:
            C["pairs"] += 1
            x, z = enc(a), enc(split(a))
            assert length[z] > length[x]
            J = int(desc[x] & desc[wi])
            special = k == 1 and a[0] == 4 and w[-1] == 4
            if special:
                frontlast = dict(x=a, w=w, J=nodes(J), L=L, lx=int(length[x]),
                                 x_in=bool(I[x]), split=dec(z), split_in=bool(I[z]),
                                 split_missing=nodes(J & ~int(desc[z])))
            if not I[x]:
                continue
            C["comparable"] += 1
            if special:
                frontlast.update(dx=int(degree[x]), dz=int(degree[z]) if I[z] else None)
            if degree[x] > L:
                C["positive_start"] += 1
                continue
            C["zero_start"] += 1
            nb = neighbors(x)
            assert np.count_nonzero(I[nb]) == L
            assert np.count_nonzero(length[nb] < length[x]) == length[x]
            up = nb[I[nb] & (length[nb] > length[x])]
            assert len(up) == L - length[x]
            elig = up[(desc[up] & J) == J]
            pos = up[degree[up] > L]
            det = elig[degree[elig] > L]
            split_status = ("outside" if not I[z] else "zero" if degree[z] == L
                            else "positive_eligible" if (int(desc[z]) & J) == J
                            else "positive_rejected")
            split_zero[split_status] += 1
            if len(pos):
                witness = int(z if split_status == "positive_rejected" else pos[0])
            else:
                choices = ids[(degree[ids] > L) & upper(x)[ids]]
                if not len(choices):
                    C["regular_above"] += 1
                    continue
                witness = int(choices[0])
            C["decisive"] += 1
            survivors[len(det)] += 1
            if len(pos) > len(det):
                C["lost_positive_neighbors"] += 1
            def record():
                return dict(x=a, w=w, J=nodes(J), L=L, dx=int(degree[x]),
                            lx=int(length[x]), split=dec(z), split_status=split_status,
                            split_degree=int(degree[z]) if I[z] else None,
                            split_length=int(length[z]), split_missing=nodes(J & ~int(desc[z])),
                            witness=(dec(witness), int(length[witness]), int(degree[witness])),
                            all_up=len(up), positive_up=len(pos), positive_eligible=len(det),
                            eligible_y_length_degree=[(dec(y),int(length[y]),int(degree[y])) for y in elig])
            if not len(det):
                C["counterexamples"] += 1
                if candidate is None:
                    candidate = record()
            else:
                score = (split_status == "positive_rejected", -len(det), len(pos), -L)
                if best is None or score > best[0]:
                    best = score, record()
            if special:
                frontlast.update(positive_up=len(pos), positive_eligible=len(det))
    print("D", n, "counts", dict(C), "split_at_zero", dict(split_zero),
          "decisive_by_detector_count", dict(sorted(survivors.items())), flush=True)
    if frontlast is not None:
        print("specified front/last insertion:", frontlast, flush=True)
    if best:
        print("near miss:", best[1], flush=True)
    if candidate:
        print("COUNTEREXAMPLE:", candidate, flush=True)
    if k == 0:
        assert C["decisive"] == 1 and survivors[1] == 1 and best[1]["positive_up"] == 8

for k in (0, 1, 2):
    run(k)
```
