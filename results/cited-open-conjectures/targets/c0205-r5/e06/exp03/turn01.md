```python
from itertools import combinations
from collections import Counter
import numpy as np

pairs = list(combinations(range(4), 2))
identity = (0, 1, 2, 3)
pc = np.fromiter((i.bit_count() for i in range(65536)), np.uint8)

def run(name, tau):
    perms = [identity] * 3 + [(1, 2, 3, 0), (1, 0, 2, 3), tau]
    ends = []
    incident = {}
    upper = []
    for (a, b), p in zip(pairs, perms):
        upper.append(np.array([
            sum(1 << p[j] for j in range(4) if not (m >> j & 1))
            for m in range(16)
        ], dtype=np.uint8))
        for j in range(4):
            u, v = 4*a+j, 4*b+p[j]
            incident[u, b] = incident[v, a] = len(ends)
            ends.append((u, v))

    # Bit 4*g+j is 1 iff edge j of lexicographic bag pair g points forward.
    def out_nibbles(w):
        out = [[] for _ in range(4)]
        for g, (a, b) in enumerate(pairs):
            m = ((w >> (4*g)) & 15).astype(np.uint8)
            out[a].append(m)
            out[b].append(upper[g][m])
        return out

    def pattern(w, edges):
        x = np.zeros(w.size, dtype=np.uint32)
        for i, (e, forward) in enumerate(edges):
            x |= (((w >> e) & 1) ^ int(not forward)) << i
        return x

    chunks = []
    for start in range(0, 1 << 24, 1 << 17):
        w = np.arange(start, start + (1 << 17), dtype=np.uint32)
        keep = np.ones(w.size, dtype=bool)
        for a, b, c in out_nibbles(w):
            keep &= ((a | b | c) == 15) & ((a & b & c) == 0)
        chunks.append(w[keep])
    w = np.concatenate(chunks)
    admissible = w.size
    strong = np.ones(w.size, dtype=bool)
    private_ext = np.zeros(w.size, dtype=np.uint32)

    # Seven undirected cuts, looking up both directions. The subset maximum
    # of the cardinalities of edge-disjoint-endpoint sets is the matching number.
    for shore in range(1, 15, 2):
        edges = []
        for e, (u, v) in enumerate(ends):
            a, b = (shore >> (u//4)) & 1, (shore >> (v//4)) & 1
            if a != b:
                edges.append((e, a))
        n = len(edges)
        idx = np.arange(1 << n, dtype=np.uint32)
        matching = np.ones(idx.size, dtype=bool)
        for v in range(16):
            inc = sum(1 << i for i, (e, _) in enumerate(edges) if v in ends[e])
            if inc:
                matching &= pc[idx & inc] <= 1
        nu = np.where(matching, pc[idx], np.uint8(0))
        for i in range(n):
            halves = nu.reshape(-1, 2, 1 << i)
            np.maximum(halves[:, 0], halves[:, 1], out=halves[:, 1])
        ok = nu >= 4
        essential = np.zeros(idx.size, dtype=np.uint32)
        for i, (e, _) in enumerate(edges):
            loses = ok & ((idx & (1 << i)) != 0) & ~ok[idx ^ (1 << i)]
            essential[loses] |= 1 << e
        x = pattern(w, edges)
        y = x ^ ((1 << n) - 1)
        strong &= ok[x] & ok[y]
        private_ext |= essential[x] | essential[y]

    w, private_ext = w[strong], private_ext[strong]
    dext = 24 - pc[private_ext & 65535] - pc[private_ext >> 16]
    print(name, "scanned", 1 << 24, "degree-admissible", admissible,
          "strong", w.size, "all interbag critical", int(np.sum(dext == 0)),
          "dispensable interbag histogram", dict(sorted(Counter(dext.tolist()).items())),
          flush=True)
    if not w.size:
        return

    # After removing the other two vertices of bag A, each outside bag still
    # lies wholly on one shore or the other (apart from the possible deletion).
    # All outgoing crossing edges must be covered by at most one OUTSIDE vertex.
    def coverable(edges, outside):
        table = np.zeros(1 << len(edges), dtype=bool)
        table[0] = True
        for z in outside:
            m = sum(1 << i for i, (e, _) in enumerate(edges) if z in ends[e])
            t = m
            while t:
                table[t] = True
                t = (t - 1) & m
        return table

    heavy_lut = np.array([
        sum(1 << (4*s+t) for s in range(4) for t in range(4)
            if (h >> s & 1) and not (h >> t & 1))
        for h in range(16)
    ], dtype=np.uint16)
    nh = np.zeros(w.size, dtype=np.uint8)
    dint = np.zeros_like(nh)
    for A, (a, b, c) in enumerate(out_nibbles(w)):
        heavy = heavy_lut[(a & b) | (a & c) | (b & c)]
        nh += pc[heavy]
        private = np.zeros(w.size, dtype=np.uint16)
        others = [B for B in range(4) if B != A]
        outside = [z for z in range(16) if z//4 != A]
        # Empty/full outside shores cannot witness a heavy arc: respectively
        # two distinct exits from s or two distinct entrances to t must be hit.
        for split in range(1, 7):
            P = {B for i, B in enumerate(others) if split >> i & 1}
            base = [(e, u//4 in P) for e, (u, v) in enumerate(ends)
                    if A not in (u//4, v//4) and ((u//4 in P) != (v//4 in P))]
            assert len(base) == 8
            x = pattern(w, base)
            ids = np.flatnonzero((heavy != 0) & coverable(base, outside)[x])
            if not ids.size:
                continue
            ww, xx = w[ids], x[ids]
            witnessed = np.zeros(ids.size, dtype=np.uint16)
            for s in range(4):
                for t in range(4):
                    if s == t:
                        continue
                    extra = [(incident[4*A + (t if B in P else s), B],
                              B < A if B in P else A < B) for B in others]
                    ok = coverable(base + extra, outside)
                    witnessed[ok[xx | (pattern(ww, extra) << 8)]] |= 1 << (4*s+t)
            private[ids] |= witnessed
        dint += pc[heavy & ~private]

    interpass = dext == 0
    print(name, "among interbag passers: (heavy intrabag, critical heavy intrabag): count",
          dict(sorted(Counter(zip(nh[interpass].tolist(),
                                  (nh-dint)[interpass].tolist())).items())))
    disp = dext + dint
    best = int(disp.min())
    best_i = int(np.argmin(disp))
    word = int(w[best_i])
    print(name, "full hits", int(np.sum(disp == 0)), "max critical / 72", 72-best,
          "attainers", int(np.sum(disp == best)), "example word", f"{word:06x}",
          "dispensable (inter,intra)", (int(dext[best_i]), int(dint[best_i])))

    # Independent definition-level verification of an attaining orientation.
    rows = [(15 << (4*(u//4))) ^ (1 << u) for u in range(16)]
    for e, (u, v) in enumerate(ends):
        if not (word >> e & 1):
            u, v = v, u
        rows[u] |= 1 << v
    rev = [sum(1 << u for u in range(16) if rows[u] >> v & 1) for v in range(16)]
    assert sorted(r.bit_count() for r in rows) == [4]*8 + [5]*8
    assert all({rows[u].bit_count(), rev[u].bit_count()} == {4, 5} for u in range(16))
    dels = [(S, 65535 ^ sum(1 << z for z in S))
            for j in range(4) for S in combinations(range(16), j)]
    def reach(adj, root, live):
        seen = todo = 1 << root
        while todo:
            bit = todo & -todo
            new = adj[bit.bit_length()-1] & live & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen
    for S, live in dels:
        root = (live & -live).bit_length()-1
        assert reach(rows, root, live) == reach(rev, root, live) == live
    dispensable, witnesses = [], {}
    for u in range(16):
        for v in range(16):
            if not (rows[u] >> v & 1):
                continue
            heavy_arc = rows[u].bit_count() == rev[v].bit_count() == 5
            rows[u] ^= 1 << v
            for S, live in dels:
                if (live >> u & 1) and (live >> v & 1) and not (reach(rows, u, live) >> v & 1):
                    if heavy_arc:
                        witnesses[u, v] = S
                    break
            else:
                dispensable.append((u, v))
            rows[u] ^= 1 << v
    assert len(dels) == 697 and len(dispensable) == best
    assert sum(u//4 != v//4 for u, v in dispensable) == int(dext[best_i])
    print(name, "row masks", tuple(rows), "697/697 strong",
          "dispensable arcs", dispensable, "critical heavy arc separators", witnesses,
          flush=True)

for name, tau in [("id", identity), ("(02)(13)", (2, 3, 0, 1)), ("(012)", (1, 2, 0, 3))]:
    run(name, tau)
```
