```python
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
import numpy as np

def geometry(q):
    @lru_cache(None)
    def rref(n, k):
        blocks = []
        for piv in combinations(range(n), k):
            free = [(i, j) for i, p in enumerate(piv)
                    for j in range(p + 1, n) if j not in piv]
            b = np.zeros((q**len(free), k, n), dtype=np.int16)
            for i, p in enumerate(piv):
                b[:, i, p] = 1
            if free:
                digits = np.arange(len(b))
                for i, j in free:
                    b[:, i, j] = digits % q
                    digits //= q
            blocks.append(b)
        return np.concatenate(blocks)

    colw = np.array([q**j for j in range(5)], dtype=np.int64)
    def keys(b):
        roww = np.array([q**(5*j) for j in range(b.shape[-2])], dtype=np.int64)
        return (b @ colw) @ roww

    bases, ids, inc = {}, {}, {}
    for k in range(1, 5):
        b = rref(5, k)
        order = np.argsort(keys(b))
        bases[k] = b[order]
        ids[k] = keys(bases[k])
        assert np.all(np.diff(ids[k]) > 0)

    # Composing two RREF embeddings preserves RREF, so keys identify
    # subspaces without elimination or counting intermediate flags.
    for k in range(2, 5):
        for j in range(1, k):
            local = rref(k, j)
            tab = np.empty((len(bases[k]), len(local)), dtype=np.int32)
            step = max(1, 16000 // len(local))
            for a in range(0, len(tab), step):
                sl = slice(a, a + step)
                target = keys((local[None] @ bases[k][sl, None]) % q)
                ix = np.searchsorted(ids[j], target)
                assert np.array_equal(ids[j][ix], target)
                tab[sl] = ix
            inc[k, j] = tab

    O, P = (0, 0, 1), (1, 1, 0)
    fibers = {}
    for v in [O] + [(1, b, c) for b in range(1, q) for c in range(q)]:
        ix = np.empty((q, q), dtype=np.int32)
        for u in product(range(q), repeat=2):
            col = np.array(u + v, dtype=np.int64)
            inv = pow(next(int(a) for a in col if a), -1, q)
            key = ((col * inv) % q) @ colw
            i = np.searchsorted(ids[1], key)
            assert ids[1][i] == key
            ix[u] = i
        fibers[v] = ix
    full = np.zeros(len(ids[1]), dtype=bool)
    for ix in fibers.values():
        full[ix] = True
    assert int(full.sum()) == len(fibers)*q*q
    u, w = np.indices((q, q))
    mask = {"F": np.ones((q, q), bool), "X": w == 0,
            "Y": u == 0, "Z": (u == 0) & (w == 0)}

    sizes = [1] + [len(ids[k]) for k in range(1, 5)] + [1]
    print("q, ambient ranks:", q, sizes, flush=True)
    assert sum(sizes) == {3: 2664, 5: 42176}[q]

    def down(k, j, vals):
        if k == 5:
            return vals.sum(axis=0, keepdims=True, dtype=np.int64)
        return vals[inc[k, j]].sum(axis=1, dtype=np.int64)

    def evaluate(place, masks):
        Q = (1, 1, 1) if place == "same" else (1, q-1, 0)
        live = full.copy()
        for v, m in zip((O, P, Q), masks):
            live[fibers[v][~mask[m]]] = False
        count = {1: live.astype(np.int64)}
        keep = {1: live, 5: np.ones(1, dtype=bool)}
        for k in range(2, 5):
            count[k] = down(k, 1, count[1])
            keep[k] = count[k] > count[k-1][inc[k, k-1]].max(axis=1)
        assert count[1].sum() > count[4].max()

        f, ends = [1], {}
        for s in range(1, 16):
            k = s.bit_length()
            t = s ^ (1 << (k-1))
            ends[s] = keep[k].astype(np.int64) if t == 0 else (
                keep[k] * down(k, t.bit_length(), ends[t]))
            f.append(int(ends[s].sum()))
        h = f.copy()
        for i in range(4):
            for s in range(16):
                if s & (1 << i):
                    h[s] -= h[s ^ (1 << i)]
        A, B, C = h[15], h[14]+h[13]+h[11], h[10]
        assert C == f[10]-f[2]-f[8]+1 and min(A, B, C) > 0
        D = B*B-4*A*C
        H = (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)

        # Independent polynomial recursion: Prop. 4.6 on each lower
        # interval, followed by Prop. 4.7 at the top. No flag h-values.
        aug = {}
        for k in range(1, 6):
            poly = np.full((sizes[k], k+1), -(-1)**k, dtype=np.int64)
            for j in range(1, k):
                L = (-(-1)**(k-j)) * down(k, j, aug[j])
                for shift in range(k-j+1):
                    poly[:, shift:shift+j+1] += L
            aug[k] = poly * keep[k][:, None]
        check = aug[5][0].copy()
        check[5] -= 1
        for j in range(1, 5):
            check[5-j:] += (-1)**(5-j) * aug[j].sum(axis=0)
        assert tuple(check) == H + (0,)
        return dict(m=masks, R=Fraction(B*B, 4*A*C), D=D,
                    G=(A,B,C), H=H, ranks=tuple(f[i] for i in (1,2,4,8)),
                    f24=f[10], Gminusq=A-q*B+q*q*C)
    return evaluate

evaluate = geometry(3)
winners = {}
results = {}
for place in ("same", "different"):
    rows = [evaluate(place, "".join(m)) for m in product("FXYZ", repeat=3)]
    results[place] = rows
    best = min(r["R"] for r in rows)
    tied = [r for r in rows if r["R"] == best]
    winners[place] = tied[0]["m"]
    print(place, "baseline:", rows[0])
    print("minimizers:", [r["m"] for r in tied], "representative:", tied[0])
    print("D range:", min(r["D"] for r in rows), max(r["D"] for r in rows),
          "max G(-q):", max(r["Gminusq"] for r in rows))
    print("min ratio by O mask:",
          {m: str(min(r["R"] for r in rows if r["m"][0] == m)) for m in "FXYZ"})
    for r in rows:
        if r["D"] <= 0:
            print("nonpositive discriminant:", place, r)
cmp = [int(a["R"] > b["R"])-int(a["R"] < b["R"])
       for a,b in zip(results["same"], results["different"])]
print("paired ratios same vs different (<,=,>):", [cmp.count(i) for i in (-1,0,1)],
      flush=True)

evaluate = geometry(5)
for place, m in winners.items():
    print("q=5", place, evaluate(place, m), flush=True)
```
