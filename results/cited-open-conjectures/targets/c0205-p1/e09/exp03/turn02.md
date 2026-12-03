```python
from collections import Counter
from itertools import combinations, permutations
from random import Random

def ids(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def reach(a, u, live):
    seen = todo = 1 << u
    while todo:
        t = todo & -todo
        new = a[t.bit_length()-1] & live & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def checks(a, b, live):
    vertices = tuple(ids(live))
    for k in range(3):
        for deleted in combinations(vertices, k):
            s = sum(1 << x for x in deleted)
            left = live ^ s
            root = (left & -left).bit_length() - 1
            yield s, left, reach(a, root, left), reach(b, root, left)

def cut(a, b, live, u, v):
    # The arc u->v is already absent. Branch on a shortest surviving path.
    if a[u].bit_count() <= 2:
        return a[u]
    if b[v].bit_count() <= 2:
        return b[v]
    mandatory = a[u] & b[v]
    if mandatory.bit_count() > 2:
        return None
    def search(s):
        layers = [1 << u]
        seen = layers[0]
        while not layers[-1] & (1 << v):
            nxt = 0
            for x in ids(layers[-1]):
                nxt |= a[x]
            nxt &= live & ~(seen | s)
            if not nxt:
                return s
            seen |= nxt
            layers.append(nxt)
        if s.bit_count() == 2:
            return None
        x = v
        for layer in reversed(layers[1:-1]):
            z = b[x] & layer
            bit = z & -z
            ans = search(s | bit)
            if ans is not None:
                return ans
            x = bit.bit_length()-1
        return None
    return search(mandatory)

def arc_certificates(a, b, live):
    cert, rem = {}, []
    for u in ids(live):
        for v in ids(a[u]):
            a[u] ^= 1 << v
            b[v] ^= 1 << u
            s = cut(a, b, live, u, v)
            if s is None:
                rem.append((u,v))
            else:
                r = reach(a, u, live ^ s)
                assert s.bit_count() == 2 and not (s | r) & (1 << v)
                cert[u,v] = s,r
            a[u] |= 1 << v
            b[v] |= 1 << u
    return cert, rem

def priority_sets(n, i, rng):
    # Change only the deletion order. Favor two groups joined through
    # prospective split vertices in one direction and >=3 return channels.
    ev, od = list(range(0,n,2)), list(range(1,n,2))
    rng.shuffle(ev)
    rng.shuffle(od)
    t = 3 if i % 4 == 0 else 4
    T = ev[:2] + od[:t-2]
    E, O = ev[2:], od[t-2:]
    lanes = 3 if t == 3 else rng.choice((3,4))
    via = 0 if t == 3 else rng.randrange(min(2, 5-lanes)+1)
    ret = list(zip(rng.sample(O, lanes), rng.sample(E, lanes)))
    middle = rng.sample(T, via)
    host = set()
    for j,(u,v) in enumerate(ret):
        if j < via:
            host.update(((u,middle[j]),(middle[j],v)))
        else:
            host.add((u,v))
    allowed = host | {(u,v) for P,Q in ((E,E),(O,O),(E,T),(T,O))
                       for u in P for v in Q if u != v}
    for G in (E,O):
        shifts = rng.sample(range(1,len(G)), 3)
        for j,u in enumerate(G):
            for h in shifts:
                v = G[(j+h) % len(G)]
                if h == shifts[0] and (
                    (G is E and any(v == y for _,y in ret)) or
                    (G is O and any(u == y for y,_ in ret))):
                    continue
                host.add((u,v))
    for x in T:
        need = 3 - int(x in middle)
        for p in sorted(E, key=lambda u: (sum(a == u for a,b in host),rng.random()))[:need]:
            host.add((p,x))
        for q in sorted(O, key=lambda v: (sum(b == v for a,b in host),rng.random()))[:need]:
            host.add((x,q))
    # Half of the seeds use just the group ordering; the other half
    # also defer a balanced subset of the allowed arcs.
    return allowed, host if i % 2 else set()

def parent(n,i):
    rng = Random(2000*n+i)
    allowed, preferred = priority_sets(n,i,rng)
    live = (1 << n)-1
    a = [live ^ (1 << x) for x in range(n)]
    b = a.copy()
    order = [(u,v) for u in range(n) for v in range(n) if u != v]
    for protect in (True,False):
        rng.shuffle(order)
        order.sort(key=lambda e: (e in allowed, e in preferred))
        for u,v in order:
            if not a[u] & (1 << v):
                continue
            if (a[u].bit_count() <= 3 + int(protect and u%2 == 0) or
                b[v].bit_count() <= 3 + int(protect and v%2 == 1)):
                continue
            a[u] ^= 1 << v
            b[v] ^= 1 << u
            if cut(a,b,live,u,v) is not None:
                a[u] |= 1 << v
                b[v] |= 1 << u
    return a,b

def leaves(a,b,xs,path=()):
    if not xs:
        yield tuple(a),path
        return
    x = xs[0]
    preds = tuple(ids(b[x]))
    assert len(preds) == a[x].bit_count() == 3
    for succ in permutations(ids(a[x])):
        pairs = tuple(zip(preds,succ))
        if any(u == v or a[u] & (1 << v) for u,v in pairs):
            continue
        aa = [r & ~(1 << x) for r in a]
        bb = [r & ~(1 << x) for r in b]
        aa[x] = bb[x] = 0
        for u,v in pairs:
            aa[u] |= 1 << v
            bb[v] |= 1 << u
        yield from leaves(aa,bb,xs[1:],path+((x,pairs),))

def score_batch(a,b,xs,pc,batch):
    # Each bit represents a legal split history. Enumerate sole-crossing
    # cuts simultaneously for all histories, not just for the best leaf.
    keep = [u for u in range(len(a)) if u not in xs]
    m = len(keep)
    full = (1 << m)-1
    alive = sum(1 << u for u in keep)
    ALL = (1 << len(batch))-1
    old = [sum(1 << j for j,v in enumerate(keep) if a[u] & (1 << v)) for u in keep]
    adds = [{} for _ in keep]
    for k,(rows,_) in enumerate(batch):
        for j,u in enumerate(keep):
            for v in ids(rows[u] & ~a[u]):
                h = keep.index(v)
                adds[j][h] = adds[j].get(h,0) | (1 << k)
    unknown = {}
    critical = {}
    for j,u in enumerate(keep):
        for h in set(ids(old[j])) | adds[j].keys():
            v = keep[h]
            if a[u].bit_count() == 3 or b[v].bit_count() == 3:
                continue
            if (u,v) in pc and not pc[u,v][0] & ~alive:
                continue
            unknown[j,h] = adds[j].get(h,ALL)
            critical[j,h] = 0
    unions = [0]*(1 << m)
    strong = ALL
    for R in range(1,full):
        bit = R & -R
        unions[R] = unions[R ^ bit] | old[bit.bit_length()-1]
        outside = full ^ R
        border = unions[R] & outside
        if outside.bit_count() < 3 or border.bit_count() > 3:
            continue
        tails = tuple(ids(R))
        possible = [(j,h,z) for j in tails for h,z in adds[j].items()
                    if outside & (1 << h)]
        for p,q in combinations(ids(outside),2):
            Y = outside ^ ((1 << p) | (1 << q))
            cross = border & Y
            if cross & (cross-1):
                continue
            if cross:
                h = cross.bit_length()-1
                sources = [j for j in tails if old[j] & cross]
                if len(sources) != 1 or (sources[0],h) not in unknown:
                    continue
                e = sources[0],h
                hit = 0
                for _,v,z in possible:
                    if Y & (1 << v):
                        hit |= z
                critical[e] |= ALL ^ hit
            else:
                hit = twice = 0
                for _,h,z in possible:
                    if Y & (1 << h):
                        twice |= hit & z
                        hit |= z
                strong &= hit
                once = hit & ~twice
                if once:
                    for j,h,z in possible:
                        if Y & (1 << h) and (j,h) in unknown:
                            critical[j,h] |= once & z
    out = {}
    for j,h in unknown:
        z = strong & unknown[j,h] & ~critical[j,h]
        if z:
            out[keep[j],keep[h]] = z
    return strong,out

def sweep(n):
    live = (1 << n)-1
    hist, counts, scores = Counter(), Counter(), Counter()
    best, example = None,None
    for i in range(64):
        a,b = parent(n,i)
        assert all(L == F == B for _,L,F,B in checks(a,b,live))
        pc,rem = arc_certificates(a,b,live)
        assert not rem
        xs = tuple(u for u in range(n) if a[u].bit_count() == b[u].bit_count() == 3)
        hist[len(xs)] += 1
        if not 1 <= len(xs) <= 4:
            continue
        counts["eligible"] += 1
        batch = list(leaves(a,b,xs))
        counts["legal"] += len(batch)
        if not batch:
            continue
        counts["parents_with_legal"] += 1
        strong,out = score_batch(a,b,xs,pc,batch)
        counts["strong"] += strong.bit_count()
        counts["parents_with_strong"] += bool(strong)
        for k in ids(strong):
            rem = tuple(e for e,z in out.items() if z & (1 << k))
            bypass = tuple(sorted(e for e in rem if e not in pc))
            inherited = tuple(sorted(e for e in rem if e in pc))
            scores[len(bypass),len(inherited)] += 1
            if best is not None and len(rem) >= best:
                continue
            rows,path = batch[k]
            aa = list(rows)
            bb = [sum(1 << u for u in range(n) if aa[u] & (1 << v)) for v in range(n)]
            left = live ^ sum(1 << x for x in xs)
            degrees = [(u,bb[u].bit_count(),aa[u].bit_count()) for u in ids(left)]
            assert all((di,do) == (b[u].bit_count(),a[u].bit_count())
                       and (di,do) != (3,3) for u,di,do in degrees)
            ch = list(checks(aa,bb,left))
            assert all(L == F == B for _,L,F,B in ch)
            cert,actual = arc_certificates(aa,bb,left)
            assert set(actual) == set(rem)
            best = len(rem)
            example = dict(seed=2000*n+i, parent_rows=a, splits=path, final_rows=rows,
                           degrees_u_in_out=degrees, checks_by_size=tuple(
                               sum(s.bit_count()==k for s,*_ in ch) for k in range(3)),
                           removable_bypasses=bypass,removable_inherited=inherited)
            if not rem:
                example.update(checks_S_live_forward_reverse=ch,
                               cert_u_v_S_R=[(u,v,s,r) for (u,v),(s,r) in cert.items()])
    print("order",n,"double_hist",sorted(hist.items()),"counts",dict(counts),
          "min",best,"score_hist",sorted(scores.items()),flush=True)
    print("first_minimizer",example,flush=True)

for n in (16,17):
    sweep(n)
```
