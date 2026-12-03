```python
from itertools import combinations, product
from collections import defaultdict, Counter
import numpy as np

pairs = list(combinations(range(4), 2))
options = defaultdict(list)
scores = []
for code in range(64):
    d = [0] * 4
    for j, (u, v) in enumerate(pairs):
        d[u if code & (1 << j) else v] += 1
    scores.append(d)
    if sorted(d) == [1, 1, 2, 2]:
        options[tuple(i for i in range(4) if d[i] == 1)].append(code)
assert len(options) == 6 and all(len(c) == 4 for c in options.values())
scores = np.array(scores)

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def reach(start, live, adj):
    seen = todo = 1 << start
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length() - 1] & live & ~seen
        seen |= new
        todo |= new
    return seen

def search(words):
    labels = list(map(int, "".join(words)))
    n, b = len(labels), max(labels) + 1
    V = (1 << n) - 1
    blocks = [[i for i in range(n) if labels[i] == z] for z in range(b)]
    assert all(len(B) == 4 for B in blocks)
    edges = []
    pos = 0
    for w in words:
        edges.extend((pos + i, pos + (i + 1) % len(w)) for i in range(len(w)))
        pos += len(w)
    assert all(labels[u] != labels[v] for u, v in edges)

    assignments, forests = [], Counter()
    for types in product(options, repeat=b):
        low = {blocks[z][j] for z in range(b) for j in types[z]}
        parent = list(range(b))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        mixed = 0
        for u, v in edges:
            if (u in low) != (v in low):
                x, y = root(labels[u]), root(labels[v])
                if x == y:
                    break
                parent[x] = y
                mixed += 1
        else:
            forests[mixed] += 1
            assignments.extend(product(*(options[t] for t in types)))
    m = len(assignments)
    print("WORDS", words, "raw", 24**b, "forest type patterns by mixed-edge count",
          dict(sorted(forests.items())), "forest orientations", m, flush=True)
    if not m:
        return

    # One bit per complete orientation, so witnesses from different graphs never mix.
    codes = np.array(assignments, dtype=np.uint8)
    ALL = (1 << m) - 1
    present, high, internal = {}, {}, []
    for z, B in enumerate(blocks):
        col = codes[:, z]
        for j, u in enumerate(B):
            high[u] = pack(scores[col, j] == 2)
        for j, (i, l) in enumerate(pairs):
            u, v = B[i], B[l]
            p = pack((col >> j) & 1)
            present[u, v], present[v, u] = p, ALL ^ p
            internal.extend([(u, v), (v, u)])
    ext = [0] * n
    for u, v in edges:
        ext[u] |= 1 << v
        ext[v] |= 1 << u
        present[u, v] = present[v, u] = ALL
    heavy = {e: p & high[e[0]] & ~high[e[1]] for e, p in present.items()}
    crit = dict.fromkeys(present, 0)
    absent = {e: ALL ^ present[e] for e in internal}
    deletions = [sum(1 << i for i in S)
                 for t in range(3) for S in combinations(range(n), t)]
    assert len(deletions) == {12: 79, 16: 137}[n]
    bad = 0

    # A cut with <=1 crossing arc splits at most one surviving bidirected edge.
    # After omitting that edge (or none), its X side is a union of components.
    for S in deletions:
        live = V ^ S
        for omit in [None] + [(u, v) for u, v in edges
                              if live & (1 << u) and live & (1 << v)]:
            if omit is not None:
                u, v = omit
                ext[u] ^= 1 << v
                ext[v] ^= 1 << u
            remaining, unions = live, [0]
            while remaining:
                c = reach((remaining & -remaining).bit_length() - 1, remaining, ext)
                unions += [x | c for x in unions]
                remaining ^= c
            if omit is not None:
                ext[u] |= 1 << v
                ext[v] |= 1 << u
            for X in unions[1:-1]:
                Y = live ^ X
                if omit is not None:
                    if bool(X & (1 << u)) == bool(X & (1 << v)):
                        continue
                    e0 = (u, v) if X & (1 << u) else (v, u)
                cross = [e for e in internal if X & (1 << e[0]) and Y & (1 << e[1])]
                prefix = [ALL]
                for e in cross:
                    prefix.append(prefix[-1] & absent[e])
                if omit is not None:
                    crit[e0] |= heavy[e0] & prefix[-1]
                else:
                    bad |= prefix[-1]
                    suffix = ALL
                    for j in range(len(cross) - 1, -1, -1):
                        e = cross[j]
                        crit[e] |= heavy[e] & prefix[j] & suffix
                        suffix &= absent[e]

    def unpack(x):
        data = np.frombuffer(x.to_bytes((m + 7) // 8, "little"), dtype=np.uint8)
        return np.unpackbits(data, bitorder="little", count=m)

    strong = unpack(ALL ^ bad).astype(bool)
    h, ri, re = np.zeros((3, m), dtype=np.int16)
    for (u, v), p in heavy.items():
        h += unpack(p)
        dest = ri if labels[u] == labels[v] else re
        dest += unpack(p & ~crit[u, v])
    hist = Counter(zip(h[strong].tolist(), ri[strong].tolist(), re[strong].tolist()))
    print("strong", int(strong.sum()), "non-strong", bad.bit_count(),
          "histogram (heavy,removable internal,removable external):",
          sorted(hist.items()), flush=True)
    if not strong.any():
        return

    idx = int(np.argmin(np.where(strong, ri + re, 1000)))
    tag = 1 << idx
    arcs = sorted(e for e, p in present.items() if p & tag)
    H = [e for e in arcs if heavy[e] & tag]
    out, inc = [0] * n, [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    assert all(sorted([out[i].bit_count(), inc[i].bit_count()]) == [3, 4]
               for i in range(n))
    checks = 0
    for S in deletions:
        live = V ^ S
        r = (live & -live).bit_length() - 1
        checks += reach(r, live, out) == live == reach(r, live, inc)
    assert checks == len(deletions)
    def verts(mask):
        return tuple(i for i in range(n) if mask & (1 << i))
    witnesses, removable = [], []
    for u, v in H:
        out[u] ^= 1 << v
        for S in deletions:
            if S & ((1 << u) | (1 << v)):
                continue
            X = reach(u, V ^ S, out)
            if not X & (1 << v):
                Y = V ^ (S | X)
                assert [(a, d) for a, d in arcs if X & (1 << a) and Y & (1 << d)] == [(u, v)]
                witnesses.append(((u, v), verts(S), verts(X)))
                break
        else:
            removable.append((u, v))
        out[u] |= 1 << v
    assert set(removable) == {e for e in H if not crit[e] & tag}
    print("minimum removable", len(removable), "attained by",
          int((strong & (ri + re == len(removable))).sum()),
          "example internal arcs", [e for e in arcs if labels[e[0]] == labels[e[1]]],
          "direct deletion checks", checks, "/", len(deletions),
          "critical heavy witnesses (arc,S,X)", witnesses,
          "removable heavy", removable, flush=True)

for words in [("012", "0102", "01212")] + [
    ("012", "01323", w) for w in ("01230123", "01230132", "01021323")
]:
    search(words)
```
