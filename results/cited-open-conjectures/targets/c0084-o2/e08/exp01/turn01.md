```python
from collections import Counter
import numpy as np
from time import monotonic

def search(name, A, cap):
    r = len(A)
    letters = "abcd"[:r]
    rho = (1,) * r
    points, index = [rho], {rho: 0}
    words, lengths, parent, last = [()], [0], [-1], [-1]
    trans = []
    for u, p in enumerate(points):
        if lengths[u] == cap:
            break
        row = []
        for s in range(r):
            h = tuple(p[j] - A[j][s] * p[s] for j in range(r))
            k = index.get(h)
            if k is None:
                k = len(points)
                index[h] = k
                points.append(h)
                words.append(words[u] + (s,))
                lengths.append(lengths[u] + 1)
                parent.append(u)
                last.append(s)
            row.append(k)
        trans.append(row)
    N = len(points)
    del points, index
    print(name, "ball", N, "layers", sorted(Counter(lengths).items()), flush=True)

    def word(u):
        return "".join(letters[s] for s in words[u]) or "e"

    def product(seq):
        u = 0
        for s in seq:
            u = trans[u][s]
        return u

    def indices(mask):
        b = mask.to_bytes((mask.bit_length()+7)//8, "little")
        return np.flatnonzero(np.unpackbits(np.frombuffer(b, dtype=np.uint8),
                                            bitorder="little"))

    down = [()]
    up = [[] for _ in range(N)]
    covers = [()]
    ideals = [1]
    bits = [1 << i for i in range(N)]
    padded = np.full((N, cap), N, dtype=np.int32)
    for u in range(1, N):
        p, s = parent[u], last[u]
        ds = (p,) + tuple(trans[h][s] for h in down[p])
        assert len(set(ds)) == lengths[u] and all(h < u for h in ds)
        down.append(ds)
        padded[u, :len(ds)] = ds
        cs = tuple(h for h in ds if lengths[h] == lengths[u]-1)
        covers.append(cs)
        ideal = bits[u]
        for h in cs:
            ideal |= ideals[h]
        ideals.append(ideal)
        for h in ds:
            up[h].append(u)
    up = [np.asarray(us, dtype=np.int32) for us in up]
    ell = np.asarray(lengths, dtype=np.int32)
    inside = np.zeros(N, dtype=bool)

    # Deliberately independent of the stored covers, ideal masks, and degree arrays.
    def certify(x, z, v):
        def subwords(u):
            I = {0}
            for s in words[u]:
                I |= {trans[h][s] for h in I}
            return I
        I = subwords(v)
        assert x in subwords(z) and z in I
        adj = {u: set() for u in I}
        for u in I:
            a = words[u]
            ds = {product(a[:i] + a[i+1:]) for i in range(len(a))}
            assert len(ds) == len(a) and ds <= I
            for h in ds:
                adj[u].add(h)
                adj[h].add(u)
        star = sorted(h for h in adj[x] if lengths[h] > lengths[x])
        L = lengths[v]
        assert len(adj[x]) == L < len(adj[z])
        assert all(len(adj[h]) == L for h in star)
        print("CERTIFICATE", name, "J=empty", "v,x,z", (word(v), word(x), word(z)),
              "lengths", (L, lengths[x], lengths[z]), "|I_v|", len(I),
              "d_v(x),d_v(z)", (len(adj[x]), len(adj[z])),
              "complete upward star", [(word(h), len(adj[h])) for h in star],
              flush=True)

    def closure(vertices):
        out = 0
        for h in reversed(vertices):
            h = int(h)
            if not out & bits[h]:
                out |= ideals[h]
        return out

    seeds = {}
    counts = Counter()
    best = None
    exempl = None
    first_seed = None
    started = monotonic()
    for v in range(N):
        L = lengths[v]
        I = indices(ideals[v])
        inside[I] = True
        q = np.bincount(padded[I, :L].ravel(), minlength=N+1)[:N] + ell - L
        assert q[v] == 0 and q[I].min() == 0
        counts["upper tops"] += 1
        counts["all cover pairs"] += len(covers[v])

        for w in covers[v]:
            if w not in seeds:
                continue
            counts["cover pairs with seed"] += 1
            right_simple = v in trans[w]
            left_simple = any(words[v][1:] == words[w] for _ in (0,)) if L else False
            if not left_simple:
                # A left simple ascent iff v w^{-1} is simple; test all
                # simple left descents by the exact products s*w.
                left_simple = any(product((s,) + words[w]) == v for s in range(r))
            ext = "right" if right_simple else "left-only" if left_simple else "neither"
            for x, z, ds, zs, qz in seeds[w]:
                counts["seed extensions"] += 1
                counts["extension " + ext] += 1
                assert q[z] >= qz - 1
                if q[x] != 0:
                    continue
                counts["n(x)=1"] += 1
                oldpos = [h for h in ds if q[h] > 0]
                oldzero_bad = [h for h in zs if q[h] > 0]
                old = set(ds) | set(zs)
                ux = up[x]
                new, = [int(h) for h in ux[inside[ux]] if int(h) not in old]
                score = (len(oldpos) == 0, len(oldzero_bad) == 0,
                         -len(oldpos)-len(oldzero_bad), -int(q[new]), -L)
                if best is None or score > best:
                    best = score
                    exempl = dict(w=word(w), v=word(v), x=word(x), z=word(z),
                                  ascent=ext, q_w_z=qz, q_v_z=int(q[z]),
                                  old_star_qw_qv=[(word(h), int(h in ds), int(q[h]))
                                                  for h in sorted(old)],
                                  new_star_qv=(word(new), int(q[new])))
                if oldpos:
                    continue
                counts["all old detectors die, x stays zero"] += 1
                if oldzero_bad:
                    continue
                counts["all old star zero, x stays zero"] += 1
                if q[new] == 0:
                    counts["survivor"] += 1
                    certify(x, z, v)
                    print(dict(counts), flush=True)
                    return

        if L < cap:
            pos = I[q[I] > 0]
            if len(pos):
                zero = int.from_bytes(np.packbits(q[:v+1] == 0, bitorder="little").tobytes(),
                                      "little")
                below_positive = closure(pos) & zero
                counts["zeros below positive"] += below_positive.bit_count()
                if below_positive:
                    high = pos[q[pos] >= 2]
                    eligible = closure(high) & below_positive
                    counts["zeros below defect >=2"] += eligible.bit_count()
                    while eligible:
                        b = eligible & -eligible
                        eligible ^= b
                        x = b.bit_length()-1
                        ux = up[x]
                        us = ux[inside[ux]]
                        assert len(us) == L-lengths[x]
                        if np.any(q[us] >= 2):
                            counts["high directly detected"] += 1
                            continue
                        ds = tuple(map(int, us[q[us] == 1]))
                        zs = tuple(map(int, us[q[us] == 0]))
                        z = next(int(h) for h in reversed(high) if ideals[int(h)] & b)
                        if not ds:
                            certify(x, z, v)
                            return
                        seeds.setdefault(v, []).append((x, z, ds, zs, int(q[z])))
                        counts["seeds"] += 1
                        if first_seed is None:
                            first_seed = dict(w=word(v), x=word(x), z=word(z),
                                              q_w_z=int(q[z]), q_w_x=0,
                                              star=[(word(int(h)), int(q[h])) for h in us])
        inside[I] = False
        if v+1 == N or lengths[v+1] != L:
            if L >= 12 and (L % 2 == 0 or L == cap):
                print(name, "through v-length", L, "seconds", round(monotonic()-started, 1),
                      dict(counts), flush=True)
    print(name, "first seed", first_seed, "closest extension", exempl, flush=True)

search("(4,6,2)", ((2,-1,0),(-2,2,-1),(0,-3,2)), 23)
search("affine B3", ((2,-1,0,0),(-1,2,-1,-1),(0,-2,2,0),(0,-1,0,2)), 21)
```
