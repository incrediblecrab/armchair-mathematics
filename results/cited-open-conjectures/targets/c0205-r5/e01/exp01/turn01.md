```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
import base64, json, zlib
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def direct(k, arcs):
    """Independent definition-based checker; S and reachable sets are bitmasks."""
    n = 2*k + 2
    full = (1 << n) - 1
    out, inc = [0]*n, [0]*n
    for u, v in arcs:
        assert u != v and not (out[u] >> v & 1)
        out[u] |= 1 << v
        inc[v] |= 1 << u
    deletions = [sum(1 << v for v in s) for j in range(k)
                 for s in combinations(range(n), j)]

    def walk(rows, s, root):
        reached = 1 << root
        parent = [-1]*n
        queue = [root]
        for u in queue:
            new = rows[u] & ~(reached | s)
            reached |= new
            for v in bits(new):
                parent[v] = u
                queue.append(v)
        return reached, parent

    trees = []
    for s in deletions:
        live = full ^ s
        root = next(bits(live))
        f, fp = walk(out, s, root)
        b, bp = walk(inc, s, root)
        if f != live or b != live:
            return None
        trees.append((s, root, fp, bp))
    witnesses = []
    for u, v in arcs:
        out[u] ^= 1 << v
        for s in deletions:
            if s & ((1 << u) | (1 << v)):
                continue
            reached, _ = walk(out, s, u)
            if not (reached >> v & 1):
                witnesses.append((u, v, s, reached))
                break
        out[u] |= 1 << v
    return dict(k=k, arcs=arcs, degrees_out_in=[
        (o.bit_count(), i.bit_count()) for o, i in zip(out, inc)],
        trees_S_root_outparents_inparents=trees, critical_u_v_S_reached=witnesses)

def search(k):
    m, n = k+1, 2*k+2
    shore, matched = (1 << m)-1, (1 << k)-1
    full = (1 << n)-1
    patterns = list(product(*[[j for j in range(m) if i != j] for i in range(k)]))
    index = {f:i for i, f in enumerate(patterns)}
    omitted = [sum(1 << (m*i+j) for i, j in enumerate(f)) for f in patterns]
    mults = [tuple(f.count(i) for i in range(m)) for f in patterns]
    def wordcount(a):
        return factorial(k) // prod(factorial(i) for i in a)
    expected = sum(map(wordcount, mults))**2

    cycle = [(i, (i+j) % n) for i in range(n) for j in range(1, k+1)]
    ctrl = direct(k, cycle)
    assert ctrl and len(ctrl["critical_u_v_S_reached"]) == n*k
    assert ctrl["degrees_out_in"] == [(k,k)]*n
    print("cycle control: k, deletion sets, critical arcs, (k,k) vertices =",
          k, len(ctrl["trees_S_root_outparents_inparents"]), n*k, n, flush=True)

    @lru_cache(None)
    def tree_masks(a, b):
        # Remove the smallest current leaf. Its neighbor must have degree >=2
        # unless this is the final edge. Orient each resulting edge Y -> X.
        deg = [1+i for i in a+b]
        result = []
        def rec(left, mask):
            if left == 2:
                x, y = [i for i in range(n) if deg[i]]
                assert x < m <= y
                result.append(mask | (1 << ((y-m)*m+x)))
                return
            u = deg.index(1)
            deg[u] = 0
            for v in (range(m, n) if u < m else range(m)):
                if deg[v] >= 2:
                    x, y = (u, v) if u < m else (v, u)
                    deg[v] -= 1
                    rec(left-1, mask | (1 << ((y-m)*m+x)))
                    deg[v] += 1
            deg[u] = 1
        rec(n, 0)
        assert len(result) == len(set(result)) == wordcount(a)*wordcount(b)
        return np.array(result, dtype=np.uint32)

    # Every failed reachability test after <=k-1 deletions has a failed test
    # after exactly k-1: retain the two endpoints while enlarging the deletion.
    # Enumerate ordered cuts P -> Q of those survivors. Record the omissions
    # required for zero base arcs to cross, and the rectangle of heavy arcs.
    rect = [[sum(b << (m*i) for i in bits(a)) for b in range(1 << m)]
            for a in range(1 << m)]
    cuts = set()
    for s in combinations(range(n), k-1):
        live = full ^ sum(1 << i for i in s)
        p = (live-1) & live
        while p:
            q = live ^ p
            px, py, qx, qy = p & shore, p >> m, q & shore, q >> m
            p = (p-1) & live
            if px & qy & matched:
                continue
            if px and qx and ((px >> k) or qx.bit_count() > 1):
                continue
            if py and qy and ((qy >> k) or py.bit_count() > 1):
                continue
            cuts.add((rect[px][qx], rect[qy][py], rect[py][qx]))
    rx, ry, heavy_rect = np.array(sorted(cuts), dtype=np.uint32).T
    okx = [(rx & mask) == rx for mask in omitted]
    oky = [(ry & mask) == ry for mask in omitted]

    # Only simultaneous relabelings of the matched pairs. For each orbit of
    # omission pairs we still enumerate ALL labeled trees of its representative.
    actions = []
    if k == 4:
        for perm in permutations(range(k)):
            perm = perm + (k,)
            inv = [perm.index(i) for i in range(k)]
            actions.append([index[tuple(perm[f[j]] for j in inv)] for f in patterns])
    seen, hist = set(), Counter()
    reps = examined = labeled = samples = 0
    saved = False
    for fi, f in enumerate(patterns):
        for gi, g in enumerate(patterns):
            if (fi, gi) in seen:
                continue
            orbit = {(a[fi], a[gi]) for a in actions} if actions else {(fi,gi)}
            seen.update(orbit)
            weight = len(orbit)
            ts = tree_masks(mults[fi], mults[gi])
            reps += 1
            examined += len(ts)
            labeled += weight*len(ts)

            rectangles = np.unique(heavy_rect[okx[fi] & oky[gi]])
            cross = ts[:,None] & rectangles[None,:]
            strong = np.all(cross != 0, axis=1)
            # In a strong candidate, a heavy arc is critical iff it is the
            # sole crossing arc for some cut. Nonheavy arcs are degree-critical.
            single = np.where((cross & (cross-np.uint32(1))) == 0, cross, np.uint32(0))
            essential = np.bitwise_or.reduce(single, axis=1, initial=np.uint32(0))
            for j, count in Counter(int(e).bit_count() for e in essential[strong]).items():
                hist[j] += weight*count
            hits = np.flatnonzero(strong & (essential == ts))

            def inspect(ti):
                mask = int(ts[ti])
                arcs = ([(i, j) for i in range(m) for j in range(m)
                         if i != j and not (i < k and f[i] == j)] +
                        [(m+i, m+j) for i in range(m) for j in range(m)
                         if i != j and not (j < k and g[j] == i)] +
                        [(i, m+i) for i in range(k)] +
                        [(m+e//m, e%m) for e in bits(mask)])
                cert = direct(k, arcs)
                assert (cert is not None) == bool(strong[ti])
                if cert:
                    assert cert["degrees_out_in"] == [(k,k+1)]*m + [(k+1,k)]*m
                    ws = cert["critical_u_v_S_reached"]
                    critical = sum(1 << ((u-m)*m+v) for u,v,_,_ in ws if u >= m > v)
                    assert critical == int(essential[ti])
                    assert len(ws) == len(arcs) - mask.bit_count() + critical.bit_count()
                return cert

            if k == 2:
                for ti in range(len(ts)):
                    inspect(ti)
            elif samples < 8:
                inspect(0)
                samples += 1
            if len(hits) and not saved:
                cert = inspect(int(hits[0]))
                assert len(cert["critical_u_v_S_reached"]) == len(cert["arcs"])
                data = zlib.compress(json.dumps(cert, separators=(",",":")).encode())
                print("HIT arcs =", cert["arcs"], flush=True)
                print("certificate (base64/zlib/JSON) =", base64.b64encode(data).decode(),
                      flush=True)
                saved = True
    assert len(seen) == len(patterns)**2 and labeled == expected
    print(dict(k=k, n=n, omission_pair_orbits_examined=reps,
               tree_completions_examined=examined, fixed_matching_labeled=labeled,
               independent_Pruefer_count=expected, not_strong=labeled-sum(hist.values()),
               strong_by_number_of_critical_heavy_arcs=dict(sorted(hist.items())),
               heavy_arcs_per_graph=2*k+1, hits=hist[2*k+1]), flush=True)

for k in (2, 3, 4):
    search(k)
```
