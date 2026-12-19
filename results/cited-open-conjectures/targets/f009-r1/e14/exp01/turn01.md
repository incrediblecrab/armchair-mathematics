```python
from itertools import combinations, combinations_with_replacement, product, islice
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import numpy as np

def rot(b):
    return ((b << 1) & 15) | (b >> 3)

reps = (0, 1, 3, 5, 7, 15)
orbits = [{b, rot(b), rot(rot(b)), rot(rot(rot(b)))} for b in reps]
layers = [set().union(*(o for j, o in enumerate(orbits) if k >> j & 1))
          for k in range(64)]
A = {0, 15, 1, 2, 4, 8}
print("Layer-mask bit representatives:", reps, flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(int, row))
        for j, w in sorted(basis.items()):
            if v[j]:
                a, b = w[j], v[j]
                v = [a*x-b*y for x, y in zip(v, w)]
        j = next((i for i, x in enumerate(v) if x), None)
        if j is not None:
            basis[j] = v
    return len(basis)

def atlas(points):
    # All oriented hyperplanes through d affinely independent pool points.
    # Integer exterior products; no floating-point hull or rank decisions.
    n, d = points.shape
    it = combinations(range(n), d)
    chunks = []
    while batch := list(islice(it, 4096)):
        v = points[np.array(batch)]
        a = v[:, 1:] - v[:, :1]
        minors = {(): np.ones(len(v), dtype=np.int64)}
        for k in range(1, d):
            minors = {
                c: sum((-1)**(k-1+j) * a[:, k-1, col] *
                       minors[c[:j]+c[j+1:]] for j, col in enumerate(c))
                for c in combinations(range(d), k)
            }
        normal = np.stack([(-1)**j * minors[tuple(i for i in range(d) if i != j)]
                           for j in range(d)], axis=1)
        keep = np.any(normal != 0, axis=1)
        if not keep.any():
            continue
        normal = normal[keep]
        normal //= np.gcd.reduce(np.abs(normal), axis=1)[:, None]
        first = np.argmax(normal != 0, axis=1)
        normal *= np.sign(normal[np.arange(len(normal)), first])[:, None]
        offset = -(normal*v[keep, 0]).sum(axis=1)
        chunks.append(np.unique(np.column_stack((normal, offset)), axis=0))
    plane = np.unique(np.concatenate(chunks), axis=0)
    plane = np.concatenate((plane, -plane))
    weights = np.left_shift(np.uint64(1), np.arange(n, dtype=np.uint64))
    bad, eq = [], []
    for p in np.array_split(plane, max(1, len(plane)//4096)):
        value = p[:, :-1] @ points.T + p[:, -1:]
        bad.append((value > 0).astype(np.uint64) @ weights)
        eq.append((value == 0).astype(np.uint64) @ weights)
    return plane, np.concatenate(bad), np.concatenate(eq), d

def facets(s, at):
    planes, outside, on, d = at
    idx = np.flatnonzero((outside & np.uint64(s)) == 0)
    active = (on[idx] & np.uint64(s)).tolist()
    candidates = {f: int(i) for f, i in zip(active, idx) if f.bit_count() >= d}
    maximal = {}
    for f in sorted(candidates, key=int.bit_count, reverse=True):
        if not any((f & q) == f for q in maximal):
            maximal[f] = candidates[f]
    return maximal

def closure(s, fs):
    out = {s}
    for f in fs:
        out.update([q & f for q in out])
    out.discard(0)
    return out

@lru_cache(None)
def grid(h, m, power):
    if power == 0:
        base = product(range(m+1), repeat=4)
    elif power == 2:
        base = ((x,y,x,y) for x,y in product(range(m+1), repeat=2))
    else:
        base = ((x,x,x,x) for x in range(m+1))
    return np.array([(*v,z) for v in base for z in range(h*m+1)], dtype=np.int64)

den = ((1,-6,15,-20,15,-6,1), (1,-2,-1,4,-1,-2,1), (1,-2,1,0,-1,2,-1))
def multiply(ns, p):
    return tuple(sum(a*ns[i-j] for j,a in enumerate(p) if j <= i)
                 for i in range(len(ns)))

def screen(h):
    tags = [(z,b) for z in range(h+1)
            for b in range(16) if z in (0,h) or b in A]
    V = np.array([(*((b >> j) & 1 for j in range(4)),z) for z,b in tags],
                 dtype=np.int64)
    def mask(pred):
        return sum(1 << i for i,(z,b) in enumerate(tags) if pred(z,b))
    ends = [[mask(lambda z,b: z == height and b in layer) for layer in layers]
            for height in (0,h)]
    mid = mask(lambda z,b: 0 < z < h)
    columns = [mask(lambda z,c: c == b) for b in range(16)]
    col = [columns[b] for z,b in tags]
    fixed2 = mask(lambda z,b: rot(rot(b)) == b)
    fixed4 = mask(lambda z,b: rot(b) == b)
    perm = [1 << tags.index((z,rot(b))) for z,b in tags]
    def rotate(f):
        return sum(perm[j] for j in bits(f))
    def required(f):
        # Three distinct collinear pool points must be in one vertical column.
        return f.bit_count() >= 3 and bool(f & ~col[(f & -f).bit_length()-1])

    H = np.column_stack((V[:,0]+V[:,2], V[:,1]+V[:,3], V[:,4]))
    K = np.column_stack((V[:,:4].sum(axis=1), V[:,4]))
    ah, ak = atlas(H), atlas(K)
    groups = {}
    for j,u in enumerate(map(tuple,H.tolist())):
        groups[u] = groups.get(u,0) | (1 << j)
    fractional = [f for (r,s,z),f in groups.items() if r%2 or s%2]
    stats, survivors = Counter(), []
    for a,b in combinations_with_replacement(range(1,64),2):
        s = ends[0][a] | ends[1][b] | mid
        if h == 1:
            v = V[list(bits(s))]
            if rank(v[1:]-v[0]) < 5:
                stats["lower_dim"] += 1
                continue
        fs2 = closure(s, facets(s,ah))
        if not any((f & s) in fs2 for f in fractional):
            stats["integral_P_g2"] += 1
            continue
        # Every subgroup-stable face is exposed by an averaged functional.
        # Its generating points are therefore exactly a projected face preimage.
        # A binary lattice point missing from the generating pool can only be
        # a vertical midpoint; its endpoints are witnesses whenever it is.
        fail2 = any(required(f) and not f & fixed2 for f in fs2)
        fs4 = closure(s, facets(s,ak))
        fail4 = any(required(f) and not f & fixed4 for f in fs4)
        if fail2 or fail4:
            stats[("fail_g2", "fail_g", "fail_both")[int(fail2)+2*int(fail4)-1]] += 1
        else:
            stats["pass"] += 1
            survivors.append((a,b,s))
    assert sum(stats.values()) == 2016
    print("height", h, "classification", dict(stats), flush=True)
    if not survivors:
        return

    av = atlas(V)
    low = [None]*3
    faithful_low = [None]*3
    zeros = [0]*3
    proper_zeros = [0]*3
    failures = 0
    digest = sha256()
    certified = Counter()
    best = None
    for a,b,s in survivors:
        fs = facets(s,av)
        planes = av[0][list(fs.values())]
        allfaces = closure(s,fs)
        seen, cert = set(), []
        for f in sorted(allfaces):
            if f in seen or not required(f):
                continue
            r = rotate(f)
            rr = rotate(r)
            seen.update((f,r,rr,rotate(rr)))
            order = 4 if r == f else 2 if rr == f else 1
            w = f & ({4:fixed4, 2:fixed2, 1:s}[order])
            assert w, (h,a,b,f,order)
            j = (w & -w).bit_length()-1
            cert.append((f,order,tags[j]))
            certified[order] += 1
        digest.update(repr((h,a,b,cert)).encode("ascii"))

        def inside(m, power):
            q = grid(h,m,power)
            return np.all(q @ planes[:,:5].T <= -m*planes[:,5], axis=1)
        ns = []
        for power,stop in ((0,4),(2,7),(1,11)):
            ns.append(tuple(int(inside(m,power).sum()) for m in range(stop+1)))
        for m in range(5):
            q = grid(h,m,0)[inside(m,0)]
            assert ns[1][m] == int(((q[:,0]==q[:,2]) & (q[:,1]==q[:,3])).sum())
            assert ns[2][m] == int(np.all(q[:,:4] == q[:,:1], axis=1).sum())
        tr = [multiply(n,p) for n,p in zip(ns,den)]
        # A degree <=4 candidate divided by its denominator gives a proper
        # rational function. Equality through 7 (resp. 11) determines both
        # period-2 cubic (resp. period-4 quadratic) Ehrhart quasipolynomials.
        # The identity numerator has degree <=4 because the binary hull is hollow.
        assert not any(tr[1][5:]) and not any(tr[2][5:]), (h,a,b,tr)
        rows = []
        for i in range(5):
            D,Y,X = (t[i] for t in tr)
            raw = (D+Y+2*X, D+Y-2*X, D-Y)
            assert all(k%4 == 0 for k in raw)
            rows.append(tuple(k//4 for k in raw))  # trivial, sign, each faithful
        for j,row in enumerate(rows[2:]):
            t = min(row[:2])
            low[j] = t if low[j] is None else min(low[j],t)
            faithful_low[j] = row[2] if faithful_low[j] is None else min(faithful_low[j],row[2])
            zeros[j] += (t == 0)
            proper_zeros[j] += (t == 0 and tr[0][j+2] > 0)
        record = (a,b,tuple(n[:5] for n in ns),tuple(t[:5] for t in tr),rows,len(cert))
        if min(map(min,rows)) < 0:
            failures += 1
            if failures <= 3:
                print("NEGATIVE", h, record, "face certificates", cert, flush=True)
        score = (sum(row[1] == 0 and row[2] > 0 for row in rows[2:]),
                 sum(min(row[:2]) == 0 and row[0] > 0 for row in rows[2:]),
                 max((tr[0][i] for i in (2,3,4) if min(rows[i][:2]) == 0),default=0))
        if best is None or score > best[0]:
            best = (score,record)
    print("height",h,"negative hulls",failures,
          "minimum real-character multiplicities by degree 2,3,4",low,
          "minimum faithful",faithful_low,"real-character zeros",zeros,
          "zeros with nonzero dimension",proper_zeros,flush=True)
    print("face orbits certified by stabilizer order",dict(certified),
          "certificate sha256",digest.hexdigest(),flush=True)
    print("boundary example (end masks, counts D/Y/X, traces D/Y/X, multiplicity rows, face orbits)",
          best[1],flush=True)

for height in (1,2):
    screen(height)
```
