```python
import numpy as np
from math import comb

def space(r):
    p = 3**np.arange(r)
    g = (np.arange(3**r)[:, None] // p) % 3
    return p, g

def find_new_parent(r):
    p, g = space(r)
    q = len(g)
    neg = ((-g) % 3) @ p
    sub = (((g[None, :, :] - g[:, None, :]) % 3) @ p).astype(np.int32)
    ev = ((g @ g.T) % 3).astype(np.uint16)
    enc = np.choose(ev, [0, 16, 1]).astype(np.uint16)
    units = tuple(map(int, p))
    # Bit j of f[s] says some multiplicities in {0,1,2} give length j and sum s.
    f = np.left_shift(np.uint32(1), g.sum(axis=1).astype(np.uint32))
    level = [(units, f, enc[list(units)].sum(axis=0, dtype=np.uint16))]
    for d in range(1, 7):
        seen, nxt = set(), []
        for h, f, spec in level:
            vs = np.flatnonzero(((f[neg] & ((1<<13)|(1<<14))) == 0) &
                                ((f & ((1<<12)|(1<<13))) == 0))
            for v in vs:
                hh = h + (int(v),)
                if d == 6:
                    # In [I_r | B] all six free coordinates are active, as
                    # are exactly those pivot coordinates with nonzero B row.
                    active = 6 + np.any(g[list(hh[r:])] != 0, axis=0).sum()
                    if active >= 10:
                        return hh + tuple(3**i for i in range(r, 7))
                    continue
                sp = spec + enc[v]
                # Invariant for finding a witness, not an isomorphism oracle.
                # Any returned parent is checked directly and has larger
                # support than every one of the 21 previously exhibited.
                marked = np.sort(3*sp + ev[list(hh)], axis=1)
                key = tuple(sorted(x.tobytes() for x in marked))
                if key in seen:
                    continue
                seen.add(key)
                ff = f | (f[sub[v]] << 1) | (f[sub[neg[v]]] << 2)
                assert not int(ff[0]) & ((1<<14)|(1<<15))
                nxt.append((hh, ff, sp))
        print("compact rank", r, "dimension", d, "retained", len(nxt), flush=True)
        level = nxt
    return None

def test(h):
    p, g = space(7)
    neg = ((-g) % 3) @ p
    terms = [v for v in h for _ in range(2)]
    def indexed(seq):
        f = np.zeros((16, len(g)), dtype=np.int64)
        f[0, 0] = 1
        for v in seq:
            src = ((g - g[v]) % 3) @ p
            f[1:] = f[1:] + f[:-1][:, src]
        assert int(f[15].sum()) == comb(len(seq), 15)
        return f
    f = indexed(terms)
    assert f[14, 0] == f[15, 0] == 0
    A = np.flatnonzero((f[13, neg] == 0) & (f[14, neg] == 0))
    A = A[A != 0]
    count = 0
    for i, a in enumerate(A):
        bs = A[i+1:]
        t = ((-g[a] - g[bs]) % 3) @ p
        hits = bs[(f[12, t] == 0) & (f[13, t] == 0)]
        if len(hits) and not count:
            seq = terms + [0, int(a), int(hits[0])]
            value = int(indexed(seq)[15, 0])
            assert value == 0
            print("COUNTEREXAMPLE:", seq, "F(15,0) =", value)
        count += len(hits)
    print("New H =", h, "|A| =", len(A), "unordered pairs =", count)
    print("|R12|, |R13|, |R14| =", [int((row != 0).sum()) for row in f[12:15]])

h = find_new_parent(4)
if h is not None:
    test(h)
else:
    print("No new parent found at compact rank 4 with this fingerprint.")
```
