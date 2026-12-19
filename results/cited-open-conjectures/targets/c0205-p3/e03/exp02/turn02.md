```python
from collections import Counter
from itertools import combinations
import numpy as np

seeds = {
    15: (25, [2576, 13312, 16432, 8708, 1033, 2564, 8576, 18944, 5126,
              296, 16521, 304, 224, 2114, 4163]),
    17: (2, [392, 8216, 56320, 77824, 65824, 16514, 10242, 276, 66629,
             16514, 8832, 41216, 3616, 36865, 124, 259, 578]),
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def idx(b):
    return b.bit_length() - 1

def cuts(active):
    bs = list(bits(active))
    return [0] + bs + [a | b for a, b in combinations(bs, 2)]

def reverse(rows):
    inc = [0] * len(rows)
    for i, row in enumerate(rows):
        for b in bits(row):
            inc[idx(b)] |= 1 << i
    return inc

def reach(rows, live, root):
    seen = todo = root
    while todo and seen != live:
        b = todo & -todo
        new = rows[idx(b)] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def reduce_edges(edges):
    kept = []
    for c in sorted(edges, key=lambda x: (x.bit_count(), x)):
        if not any(t & c == t for t in kept):
            kept.append(c)
    return kept

def requirements(rows, inc, active, dels):
    sources, sinks = set(), set()
    for s in dels:
        live = left = active ^ s
        while left:
            pivot = left & -left
            f = reach(rows, live, pivot)
            r = reach(inc, live, pivot)
            c = f & r
            if s.bit_count() <= 1 and c != live:
                return None  # deleting z together with s witnesses failure
            if r == c:
                sources.add(c)
            if f == c:
                sinks.add(c)
            left &= ~c
    return reduce_edges(sources), reduce_edges(sinks)

def transversals(edges, x, zb, active):
    ok = (x & zb) == 0
    for c in edges:
        ok &= (x & c) != 0
    minimal = ok.copy()
    for b in bits(active):
        minimal &= ~(((x & b) != 0) & ok[x ^ b])
    return x[minimal].tolist()

def certificate(rows):
    n = len(rows)
    full = (1 << n) - 1
    ds = cuts(full)
    inc = reverse(rows)
    for s in ds:
        live = full ^ s
        root = live & -live
        assert reach(rows, live, root) == reach(inc, live, root) == live
    witnesses = []
    for i, row in enumerate(rows):
        for b in bits(row):
            rows[i] ^= b
            a = 1 << i
            s = next((s for s in ds if not s & (a | b)
                      and not reach(rows, full ^ s, a) & b), None)
            assert s is not None, (i, idx(b), rows)
            witnesses.append((i, idx(b), s))
            rows[i] |= b
    return len(ds), witnesses

for n, (seed_id, orig) in seeds.items():
    orig_in = reverse(orig)
    full = (1 << n) - 1
    x = np.arange(1 << n, dtype=np.int32)
    seed_j = sum(r.bit_count() == c.bit_count() == 3 for r, c in zip(orig, orig_in))
    best_global = None
    totals = Counter()
    best_hist = Counter()
    print("ORDER", n, "seed", seed_id, "joints", seed_j, flush=True)
    print("z | out-sets in-sets | pairs raw-min | all-critical min | best out-mask in-mask")
    for z in range(n):
        zb = 1 << z
        active = full ^ zb
        H = [0 if i == z else row & active for i, row in enumerate(orig)]
        I = reverse(H)
        if any(r.bit_count() == c.bit_count() == 2 for r, c in zip(H, I)):
            continue
        ds = cuts(active)
        base = requirements(H, I, active, ds)
        assert base is not None
        P = transversals(base[0], x, zb, active)  # z -> P
        Q = transversals(base[1], x, zb, active)  # Q -> z
        assert orig[z] in P and orig_in[z] in Q
        good = [(1 << len(Q)) - 1] * len(P)
        for i, row in enumerate(H):
            for b in bits(row):
                j = idx(b)
                H[i] ^= b
                I[j] ^= 1 << i
                req = requirements(H, I, active, ds)
                H[i] |= b
                I[j] |= 1 << i
                if req is None:
                    continue
                src, snk = req
                # Pairs still hitting both families would leave this old arc removable.
                qpass = sum(1 << t for t, q in enumerate(Q) if all(q & c for c in snk))
                if qpass:
                    for t, p in enumerate(P):
                        if all(p & c for c in src):
                            good[t] &= ~qpass
        assert good[P.index(orig[z])] & (1 << Q.index(orig_in[z]))
        def degmask(rows, d):
            return sum(1 << i for i, r in enumerate(rows) if r.bit_count() == d)
        i2, i3, o2, o3 = (degmask(I, 2), degmask(I, 3), degmask(H, 2), degmask(H, 3))
        tight_out = [(o2 & q) | (o3 & ~q) for q in Q]
        rawmin = n + 1
        best = None
        for ip, p in enumerate(P):
            tight_in = (i2 & p) | (i3 & ~p)
            for iq, q in enumerate(Q):
                j = ((tight_in & tight_out[iq]).bit_count()
                     + int(p.bit_count() == q.bit_count() == 3))
                rawmin = min(rawmin, j)
                if (good[ip] >> iq) & 1 and (best is None or j < best[0]):
                    best = (j, p, q)
        j, p, q = best
        rebuilt = [p if i == z else r | (zb if q & (1 << i) else 0)
                   for i, r in enumerate(H)]
        degrees = [(c.bit_count(), r.bit_count()) for c, r in zip(reverse(rebuilt), rebuilt)]
        assert degrees.count((3, 3)) == j <= seed_j
        checks, blockers = certificate(rebuilt)
        count = sum(t.bit_count() for t in good)
        print(z, "|", len(P), len(Q), "|", len(P)*len(Q), rawmin,
              "|", count, j, "|", p, q, flush=True)
        totals.update(cores=1, pairs=len(P)*len(Q), allcritical=count,
                      improved=int(j < seed_j), raw_zero_cores=int(rawmin == 0))
        best_hist[j] += 1
        if best_global is None or j < best_global[0]:
            best_global = (j, z, p, q, rebuilt, degrees, checks, len(blockers))
        if j == 0:
            print("ZERO: row masks", rebuilt, "degree pairs (in,out)", degrees,
                  "intact checks", checks, "blockers (tail,head,S-mask)", blockers, flush=True)
    print("TOTALS", dict(totals), "core-minimum histogram", sorted(best_hist.items()))
    print("BEST (j,z,P,Q,rows,degrees(in,out),intact checks,critical arcs)", best_global)
```
