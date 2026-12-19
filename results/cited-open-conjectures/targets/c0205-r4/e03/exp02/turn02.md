```python
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import numpy as np

work = Path("/home/runner/work/_temp/w/cubic_matching_u29ia6pn")
pop8 = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

def popcount(a):
    return int(pop8[np.ascontiguousarray(a).view(np.uint8)].sum(dtype=np.int64))

def expand(a, K):
    b = np.ascontiguousarray(a, dtype="<u8").view(np.uint8).reshape(-1, 8)
    return np.unpackbits(b, axis=1, bitorder="little")[:, :K]

def components(adj, live):
    parts = []
    while live:
        todo = live & -live
        part = 0
        while todo:
            b = todo & -todo
            todo ^= b
            part |= b
            todo |= adj[b.bit_length()-1] & live & ~part
        parts.append(part)
        live ^= part
    return parts

def subsums(parts):
    out = [0]
    for p in parts:
        out += [s | p for s in out]
    return out

def make_tables(m):
    # A trit records whether the reference direction of an edge crosses
    # L->R (1), R->L (2), or neither (0). Each bit is one orientation.
    K = 1 << (m-1)
    no_lr, no_rl, unique = [], [], []
    for code in range(3**m):
        d = [(code // 3**i) % 3 for i in range(m)]
        left = right = 0
        sole = [0]*m
        for o in range(K):
            lr = rl = 0
            for i, t in enumerate(d):
                if not t:
                    continue
                reverse = bool(i and ((o >> (i-1)) & 1))
                if (t == 1) != reverse:
                    lr |= 1 << i
                else:
                    rl |= 1 << i
            bit = 1 << o
            if not lr:
                left |= bit
            if not rl:
                right |= bit
            for z in (lr, rl):
                if z and not (z & (z-1)):
                    sole[z.bit_length()-1] |= bit
        no_lr.append(left)
        no_rl.append(right)
        unique.append(sole)
    return tuple(np.array(x, dtype=np.uint64) for x in (no_lr, no_rl, unique))

def matchings(eligible, mask, n, prefix=()):
    if not mask:
        yield prefix
        return
    b = mask & -mask
    u = b.bit_length()-1
    rest = mask ^ b
    choices = eligible[u] & rest
    while choices:
        c = choices & -choices
        choices ^= c
        v = c.bit_length()-1
        yield from matchings(eligible, rest ^ c, n, prefix + (n*u+v,))

def direct_certificate(adj, added):
    n = len(adj)
    full = (1 << n)-1
    out = adj.copy()
    for u,v in added:
        assert not out[u] & (1 << v)
        out[u] |= 1 << v
    inc = [sum(1 << u for u in range(n) if out[u] & (1 << v)) for v in range(n)]
    dels = [sum(1 << v for v in S) for k in range(3) for S in combinations(range(n), k)]

    def reach(a, live, source):
        seen = todo = 1 << source
        while todo:
            b = todo & -todo
            todo ^= b
            new = a[b.bit_length()-1] & live & ~seen
            todo |= new
            seen |= new
        return seen

    for S in dels:
        live = full ^ S
        root = (live & -live).bit_length()-1
        assert reach(out, live, root) == reach(inc, live, root) == live
    witnesses, dispensable = [], []
    for u in range(n):
        for v in range(n):
            if not out[u] & (1 << v):
                continue
            out[u] ^= 1 << v
            for S in dels:
                if S & ((1 << u) | (1 << v)):
                    continue
                L = reach(out, full ^ S, u)
                if not L & (1 << v):
                    witnesses.append([u, v, S, L])
                    break
            else:
                dispensable.append([u,v])
            out[u] |= 1 << v
    assert not set(map(tuple, dispensable)).intersection(added)
    return dict(core_masks=adj, added=added, out_masks=out,
                degrees_in_out=[[inc[v].bit_count(),out[v].bit_count()] for v in range(n)],
                strong_deletion_checks=len(dels), dispensable=dispensable,
                witnesses_uv_deletedMask_reachableMask=witnesses)

for n in (12,14):
    inventory = json.loads((work / f"cores{n}.json").read_text())
    m, full = n//2, (1 << n)-1
    K = 1 << (m-1)
    all_o = np.uint64((1 << K)-1)
    no_lr, no_rl, unique = make_tables(m)
    both = all_o ^ (no_lr | no_rl)
    weights = np.array([3**i for i in range(m)], dtype=np.uint16)
    dels = [sum(1 << v for v in S) for k in range(3) for S in combinations(range(n), k)]
    stats, hist = Counter(), Counter()
    best, record = 3*n+1, None
    for g in inventory:
        nm = g["matchings"]
        if not nm:
            continue
        adj = g["adj"]
        M = np.array(list(matchings(g["eligible"], full, n)), dtype=np.uint16)
        assert M.shape == (nm, m)
        stats["matchings"] += nm
        stats["orientations"] += nm*K

        def code(L, R, rows):
            p = np.array([(L >> v) & 1 for v in range(n)], dtype=np.uint16)
            q = np.array([(R >> v) & 1 for v in range(n)], dtype=np.uint16)
            d = p[:,None]*q + 2*q[:,None]*p
            return d.ravel()[rows] @ weights

        strong = np.full(nm, all_o, dtype=np.uint64)
        witnessed = np.zeros((nm,m), dtype=np.uint64)
        for S, parts in g["cuts"]:
            live = full ^ S
            # One representative per complementary pair of component unions.
            for extra in subsums(parts[1:]):
                L = parts[0] | extra
                R = live ^ L
                if R:
                    t = code(L, R, M)
                    strong &= both[t]
                    witnessed |= unique[t]
        count_strong = popcount(strong)
        stats["strong"] += count_strong
        stats["cores_with_strong"] += int(bool(count_strong))
        good = strong & np.bitwise_and.reduce(witnessed, axis=1)
        count_good = popcount(good)
        if not count_good:
            continue
        stats["strong_all_added_critical"] += count_good
        stats["cores_with_strong_all_added_critical"] += 1
        active = good != 0
        M, good = M[active], good[active]
        stats["matchings_with_strong_all_added_critical"] += len(M)
        valid = expand(good, K).astype(bool)
        bad = np.zeros(valid.shape, dtype=np.uint8)

        for u in range(n):
            for v in range(u+1, n):
                if not adj[u] & (1 << v):
                    continue
                H = adj.copy()
                H[u] ^= 1 << v
                H[v] ^= 1 << u
                uv = np.zeros_like(good)
                vu = np.zeros_like(good)
                for S in dels:
                    if S & ((1 << u) | (1 << v)):
                        continue
                    live = full ^ S
                    parts = components(H, live)
                    U = next(p for p in parts if p & (1 << u))
                    if U & (1 << v):
                        continue
                    # uv is a bridge of G-S. Other components may be on either side.
                    others = [p for p in parts if p != U and not p & (1 << v)]
                    for extra in subsums(others):
                        L = U | extra
                        t = code(L, live ^ L, M)
                        uv |= no_lr[t]
                        vu |= no_rl[t]
                bad += expand(good & ~uv, K)
                bad += expand(good & ~vu, K)

        values, counts = np.unique(bad[valid], return_counts=True)
        hist.update({int(v): int(c) for v,c in zip(values,counts)})
        lo = int(values[0])
        if lo < best:
            best = lo
            i,o = map(int, np.argwhere(valid & (bad == best))[0])
            added = []
            for j,e in enumerate(M[i]):
                u,v = divmod(int(e), n)
                if j and ((o >> (j-1)) & 1):
                    u,v = v,u
                added.append((u,v))
            record = direct_certificate(adj, added)
            assert len(record["dispensable"]) == best
            record["core_id"] = g["core"]
            print("new minimum", n, best, "core", g["core"], flush=True)

    assert stats["matchings"] == sum(g["matchings"] for g in inventory)
    assert sum(hist.values()) == stats["strong_all_added_critical"]
    print("ORDER", n, "counts", dict(stats), "dispensable core arcs histogram",
          dict(sorted(hist.items())), flush=True)
    if record is not None:
        print("best independently checked", json.dumps(record), flush=True)
    result = dict(counts=dict(stats), histogram=dict(hist), best=record)
    (work / f"result{n}.json").write_text(json.dumps(result, separators=(",",":")))
```
