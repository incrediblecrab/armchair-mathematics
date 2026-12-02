```python
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for k in (1, 2, 4, 8, 16, 32):
        x ^= x >> k
    return x

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

def seed_cuts(n):
    cuts = {s: {} for s in range(4, 11)}
    count = 0
    for a in range(3, 6):
        for d in range(1, a):
            total = n - 2*a - d
            for b in range(1, total - 1):
                for c in range(1, total - b):
                    e = total - b - c
                    x = int("0"*a + "1"*b + "0"*a + "1"*c + "0"*d + "1"*e, 2)
                    r = min(map(rank, rotations(x, n)))
                    count += 1
                    for s, blocks in cuts.items():
                        C = ((r >> (s+1)) << (s+1)) + (1 << s)
                        blocks.setdefault(C, (a, b, c, d, e))
    return count, cuts

def first_occurrences(t, n):
    # Under left rotation, new prefix parities are p_2^p_1, ...,
    # p_n^p_1, p_n. All rotations have the same last rank digit.
    m = (1 << (n-1)) - 1
    q = t >> 1
    p = t & 1
    z = q
    ok = np.ones(t.shape, dtype=bool)
    for _ in range(1, n):
        z = (((z << 1) | p) ^ -(z >> (n-2))) & m
        ok &= z >= q
        if not ok.any():
            break
    return ok

def nearest(C, s, n, right):
    result = np.full(C.size, -1, dtype=np.int64)
    pending = np.arange(C.size)
    start = 0
    while pending.size and start < (1 << s):
        stop = min(1 << s, max(1, 4*start))
        offsets = np.arange(start, stop, dtype=np.int64)
        rows = max(1, 65536 // offsets.size)
        for k in range(0, pending.size, rows):
            ix = pending[k:k+rows]
            base = C[ix, None]
            t = base + offsets if right else base - 1 - offsets
            ok = first_occurrences(t, n)
            good = ok.any(axis=1)
            idx = np.flatnonzero(good)
            result[ix[idx]] = t[idx, ok[idx].argmax(axis=1)] if idx.size else []
        pending = pending[result[pending] < 0]
        start = stop
    return result

def certificate(n, u, v):
    # Independent verifier: literal string rotations and running prefix XOR.
    def ranks(t):
        w = format(gray(t), f"0{n}b")
        out = []
        for j in range(n):
            p = r = 0
            for bit in w[j:] + w[:j]:
                p ^= int(bit)
                r = 2*r + p
            out.append(r)
        return out
    assert min(ranks(u)) == u and min(ranks(v)) == v
    spans = []
    for t in range(u+1, v):
        rr = ranks(t)
        j = next(j for j, r in enumerate(rr) if r < t)
        if spans and spans[-1][2] == j:
            spans[-1][1] = t
        else:
            spans.append([t, t, j])
    ds = [(gray(u) ^ y).bit_count() for y in rotations(gray(v), n)]
    return dict(words=(format(gray(u), f"0{n}b"), format(gray(v), f"0{n}b")),
                displayed=ds[0], rotational=min(ds), shift=ds.index(min(ds)),
                skipped_witnesses_inclusive=spans)

for n in (41, 43, 47):
    seeds, cuts = seed_cuts(n)
    totals = np.zeros(7, dtype=np.int64)
    longest = None
    best = {}
    print("n", n, "seeds", seeds, flush=True)
    print("s distinct_cuts left_only right_only both both_with_skips unequal_sum max_skipped")
    for s, blocks in cuts.items():
        C = np.array(sorted(blocks), dtype=np.int64)
        U = nearest(C, s, n, False)
        V = nearest(C, s, n, True)
        both = (U >= 0) & (V >= 0)
        assert np.all((U >= 0) | (V >= 0))  # every block contains its seed
        gap = V - U - 1
        unequal = both & (U + V != 2*C - 1)
        ix = np.flatnonzero(both)
        maxskip = -1
        if ix.size:
            i = ix[gap[ix].argmax()]
            maxskip = int(gap[i])
            item = (maxskip, s, int(C[i]), int(U[i]), int(V[i]), blocks[int(C[i])])
            if longest is None or item[0] > longest[0]:
                longest = item
        row = [C.size, int(((U >= 0) & ~both).sum()), int(((V >= 0) & ~both).sum()),
               int(both.sum()), int((both & (gap > 0)).sum()), int(unequal.sum()), maxskip]
        totals[:6] += row[:6]
        totals[6] = max(totals[6], maxskip)
        print(s, *row, flush=True)
        for i in np.flatnonzero(unequal):
            u, v, mid = int(U[i]), int(V[i]), int(C[i])
            ds = [(gray(u) ^ y).bit_count() for y in rotations(gray(v), n)]
            assert ds[0] > 1
            kind = "displayed_only" if min(ds) == 1 else "nonedge"
            item = (v-u-1, s, mid, u, v, blocks[mid])
            if kind not in best or item < best[kind]:
                best[kind] = item
    print("totals", totals.tolist(), "longest (skipped,s,C,u,v,(a,b,c,d,e))", longest)
    for kind, item in best.items():
        _, s, mid, u, v, params = item
        print("COUNTEREXAMPLE", kind, n, item, certificate(n, u, v), flush=True)
    if not best and longest is not None:
        _, _, _, u, v, _ = longest
        cert = certificate(n, u, v)
        print("longest independently verified; displayed, rotational, witness spans:",
              cert["displayed"], cert["rotational"], len(cert["skipped_witnesses_inclusive"]),
              flush=True)
```
