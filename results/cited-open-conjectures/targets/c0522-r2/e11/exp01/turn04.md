```python
from time import monotonic
from functools import lru_cache

with open("/tmp/ly24_search_o5wwrpz1.py") as f:
    exec(compile(f.read(), f.name, "exec"))

def audit(R):
    p = np.zeros(1 << 24, dtype=np.uint16)
    p[0] = 1
    for h, (u, v) in enumerate(E):
        if R >> h & 1:
            continue
        w, z = 1 << u, 1 << v
        p[z:2*z].reshape(-1, 2, w)[:, 1, :] += p[:z].reshape(-1, 2, w)[:, 0, :]
    q = p[F]
    assert p[X] == p[Y] == 0
    bad = np.flatnonzero(q == 0)
    if len(bad):
        s = int(F[bad[0]])
        return len(bad), tuple(inds(s)), int(p[(X | Y) ^ s])
    return 0, int(q.min()), None

def es(m):
    return [E[h] for h in inds(m)]

def probe(R, K, keys, maxopts):
    H = mandatory(R, K)
    best = None
    for key in keys:
        I = [h for h in inds(H) if maps[h][0] == key]
        if not I:
            continue
        if key not in db:
            build(key)
            print("  template masks", key, len(db[key][0]), flush=True)
        for h in I:
            opts = query(h, R, K)
            n = opts.bit_count()
            if n == 0:
                return h, []
            if n > maxopts or (best and n >= len(best[1])):
                continue
            branches = [realmask(h, z) for z in inds(opts)]
            if all(m & ~R for m in branches):
                best = h, branches
    return best

tic = monotonic()
for sizes in [(3,9,5,7), (3,9,3,9), (5,7,5,7)]:
    setup(sizes)
    key = (0,2)
    x,y = types[key]
    h = ei[x,y]
    K = 1 << h
    keys = list(dict.fromkeys(maps[ei[tuple(sorted((B[i][0],B[j][int(i==j)])))]] [0]
                             for i,j in [(0,2),(0,3),(1,2),(0,0),(2,2)]))
    print("seed", sizes, "root edge", (x,y), "number of profiles", len(profiles(*key)),
          "small-block probe types", keys, flush=True)
    stats = Counter()
    for j,(t,rows) in enumerate(profiles(*key)):
        R = next(embeddings(*key,rows,first=True))
        bad, a, b = audit(R)
        print(" root", j, "barrier", t, "rows", rows, "removed", es(R),
              "bad_mixed", bad, "first_bad_and_complement_P" if bad else "min_mixed_P",
              (a,b) if bad else a, flush=True)
        if bad:
            stats["mixed failure"] += 1
            continue
        z = probe(R,K,keys,40)
        if z is None:
            stats["open"] += 1
            print("  no branch of width <=40", flush=True)
            continue
        e, masks = z
        if not masks:
            stats["no edge witness"] += 1
            print("  mandatory edge without any template", E[e], flush=True)
            continue
        second = Counter()
        for m in masks:
            R2, K2 = R | m, K | (1 << e)
            assert R2 & K2 == 0
            assert all((R2 & I).bit_count() <= c for I,c in zip(inc,cap))
            zz = probe(R2,K2,keys,0)
            if zz is not None:
                assert not zz[1]
                second["no edge witness"] += 1
                if len(masks) <= 4:
                    print("  forced edge", E[e], "additional deletions", es(m & ~R),
                          "leave mandatory edge without template", E[zz[0]], flush=True)
                continue
            bad2, a2, b2 = audit(R2)
            second["mixed failure" if bad2 else "open"] += 1
            if len(masks) <= 4:
                print("  forced edge", E[e], "additional deletions", es(m & ~R),
                      "mixed audit", (bad2,a2,b2), flush=True)
        print("  branch", E[e], "width",len(masks),"outcomes",dict(second),flush=True)
        stats["open" if second["open"] else "second-level elimination"] += 1
    print("summary", sizes, dict(stats), "elapsed", round(monotonic()-tic,2), flush=True)
```
