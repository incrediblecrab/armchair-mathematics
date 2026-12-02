```python
import time
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

start = time.monotonic()
E = tuple(range(1, 9))

def generators(kind):
    return [(i, i+1, 1) for i in range(7)] + [
        (7, 7, -1) if kind == "B8" else (6, 7, -1)]

def rmult(x, t):
    i, j, f = t
    y = list(x)
    y[i], y[j] = f*x[j], f*x[i]
    return tuple(y)

def lmult(t, x):
    m = rmult(E, t)
    return tuple(m[a-1] if a > 0 else -m[-a-1] for a in x)

def allref(kind):
    S = generators(kind)
    return S + [r for r in (
        [(i, j, f) for i in range(8) for j in range(i+1, 8) for f in (1, -1)]
        + ([(i, i, -1) for i in range(8)] if kind == "B8" else []))
        if r not in S]

def orderkey(a):
    return a if a > 0 else 17+a

def inverted(x, t):
    i, j, f = t
    return orderkey(x[i]) > orderkey(f*x[j])

@lru_cache(None)
def stripping_word(kind, y):
    S = generators(kind)
    word = []
    while y != E:
        s = next(s for s in S if inverted(y, s))
        word.append(s)
        y = rmult(y, s)
    return tuple(word)

def leq(kind, x, y):
    for s in stripping_word(kind, y):
        if inverted(x, s):
            x = rmult(x, s)
    return x == E

def direct(kind, x, w):
    # Independent full-group certificate, with no quotient or orbit algorithms.
    S, T = generators(kind), allref(kind)
    R = [s for s in S if inverted(w, s)]
    L = sum(inverted(w, t) for t in T)
    def degree(a):
        return sum(leq(kind, lmult(t, a), w) for t in T)
    assert leq(kind, x, w) and all(inverted(x, s) for s in R)
    allmax, raw = [], []
    for t in T:
        y = lmult(t, x)
        if leq(kind, x, y) and leq(kind, y, w):
            d = degree(y)
            if d > L:
                raw.append(t)
            if all(inverted(y, s) for s in R):
                allmax.append((t, y, len(stripping_word(kind, y)), d))
    return dict(w=w, L=L, R=tuple(S.index(s)+1 for s in R), x=x,
                length_x=len(stripping_word(kind, x)), degree_x=degree(x),
                raw_positive=len(raw), simple_positive=sum(t in S for t in raw),
                all_upward_maximal=[((i+1, j+1, f), y, l, d) for (i,j,f),y,l,d in allmax])

for kind in ("B8", "D8"):
    print("Independent codimension-one check", kind,
          direct(kind, (-3,2,1,-4,-5,-6,-7,-8), (-1,-2,-4,-3,-5,-6,-7,-8)),
          flush=True)

def domweight(kind, K):
    a = [0]*8
    if kind == "B8":
        a[7] = int(7 in K)
        last = 6
    else:
        a[6] = int(6 in K)+int(7 in K)
        a[7] = int(7 in K)-int(6 in K)
        last = 5
    for i in range(last, -1, -1):
        a[i] = a[i+1]+int(i in K)
    return tuple(a)

def pack(a):
    return sum((8+z) << (5*i) for i, z in enumerate(a))

def refl(v, t):
    i, j, f = t
    a, b = (v >> (5*i)) & 31, (v >> (5*j)) & 31
    if i == j:
        return v ^ ((a ^ (16-a)) << (5*i))
    c, d = (b, a) if f == 1 else (16-b, 16-a)
    return v ^ ((a ^ c) << (5*i)) ^ ((b ^ d) << (5*j))

def cosetweight(h, v):
    a = [0]*8
    for i, j in enumerate(h):
        a[abs(j)-1] = v[i] if j > 0 else -v[i]
    return pack(a)

def dualwindow(H):
    a = [0]*8
    for i in range(8):
        j = ((int(H) >> (5*i)) & 31)-8
        a[abs(j)-1] = -i-1 if j > 0 else i+1
    return tuple(a)

def orbit(kind, K):
    S = generators(kind)
    v = domweight(kind, K)
    V = np.array([pack(v)], dtype=np.uint64)
    H = np.array([pack(E)], dtype=np.uint64)
    vs, hs, layers = [], [], []
    n = 0
    while True:
        vs.append(V)
        hs.append(H)
        layers.append((n, n+len(V)))
        n += len(V)
        vs1, hs1 = [], []
        for t in S:
            i,j,f = t
            a,b = (V >> (5*i)) & 31, (V >> (5*j)) & 31
            asc = a > b if f == 1 else a+b > 16
            if asc.any():
                vs1.append(refl(V[asc], t))
                hs1.append(refl(H[asc], t))
        if not vs1:
            break
        V,k = np.unique(np.concatenate(vs1), return_index=True)
        H = np.concatenate(hs1)[k]
    V, H = np.concatenate(vs), np.concatenate(hs)
    order = np.argsort(V).astype(np.int32)
    sortedV = V[order]
    def locate(weights):
        return order[np.searchsorted(sortedV, weights)]
    A = np.stack([locate(refl(V, s)) for s in S])
    rank = np.empty(n, dtype=np.uint8)
    for k,(lo,hi) in enumerate(layers):
        rank[lo:hi] = k
    return v,V,H,A,rank,layers,locate

def group_jobs(kind, shell):
    S = generators(kind)
    front, seen = [E], {E}
    for _ in range(shell):
        nxt = []
        for u in front:
            for s in S:
                b = rmult(u,s)
                if b not in seen:
                    seen.add(b)
                    nxt.append(b)
        front = nxt
    groups = defaultdict(lambda: defaultdict(list))
    for u in front:
        K = tuple(i for i,s in enumerate(S) if inverted(u,s))
        inv = tuple(-j for j in dualwindow(pack(u)))
        L = tuple(i for i,s in enumerate(S) if not inverted(inv,s))
        groups[K][L].append(u)
    return groups

stats, best = defaultdict(Counter), {}
completed = []
failures = 0

def scan(kind, shell, K, byL):
    global failures
    S,T = generators(kind),allref(kind)
    nt = len(T)
    Lw = nt-shell
    v,V,H,A,rank,layers,locate = orbit(kind,K)
    ids = np.arange(len(V),dtype=np.int32)
    count = stats[kind,shell]
    for L,tops in byL.items():
        # Both I_w and its degrees are W_L-stable. Map every quotient point
        # to its double-coset minimum by simple left descents in the dual.
        parent = ids.copy()
        for i in L:
            np.minimum(parent,A[i],out=parent)
        for lo,hi in layers[1:]:
            parent[lo:hi] = parent[parent[lo:hi]]
        rep = np.flatnonzero(parent == ids)
        cls = np.empty(len(V),dtype=np.int32)
        cls[rep] = np.arange(len(rep),dtype=np.int32)
        cls = cls[parent]
        size = np.bincount(cls)
        del parent
        cr = rank[rep]
        C = np.stack([cls[locate(refl(V[rep],t))] for t in T])
        low = np.where(cr[C] < cr, C, -1)
        cuts = np.r_[0,np.flatnonzero(np.diff(cr))+1,len(rep)]

        # Projection to double minima is order-preserving. Every projected
        # Bruhat edge between distinct classes is strict, and projecting a
        # saturated chain gives a path. Reflection destinations from a
        # given class are exhausted at its representative by W_L-conjugacy.
        def close(seed):
            arr = np.r_[seed, np.zeros(1,dtype=seed.dtype)]
            for lo,hi in zip(cuts[:-1],cuts[1:]):
                np.maximum(arr[lo:hi], arr[low[:,lo:hi]].max(axis=0),
                           out=arr[lo:hi])
            return arr[:-1]
        for u in tops:
            w = tuple(-j for j in u)
            p = int(locate(np.uint64(cosetweight(u,v))))
            pc = cls[p]
            assert rep[pc] == p and rank[p] == shell and dualwindow(H[p]) == w
            inside = close(np.arange(len(rep)) == pc)
            d = inside[C].sum(axis=0,dtype=np.uint8)
            assert d[pc] == Lw and np.all(d[inside] >= Lw)
            pos, zero = inside & (d > Lw), inside & (d == Lw)
            count.update(tops=1,pairs=int(size[inside].sum()),zero=int(size[zero].sum()))
            if not pos.any():
                continue
            wit = close(np.where(pos,np.arange(1,len(rep)+1,dtype=np.int32),0))
            elig = zero & (wit > 0)
            if not elig.any():
                continue
            hh = np.flatnonzero(elig[cls])
            count["eligible"] += len(hh)
            for h in np.array_split(hh, (len(hh)+8191)//8192):
                nbs = np.stack([locate(refl(V[h],t)) for t in T])
                up = rank[nbs] < rank[h]
                raw = up & pos[cls[nbs]]
                simple = raw[:8].sum(axis=0)
                minimal = np.stack([refl(H[h],t) == H[nbs[i]] for i,t in enumerate(T)])
                assert not np.any(raw[:8] & ~minimal[:8])
                keep = raw & minimal
                nr,nk = raw.sum(axis=0), keep.sum(axis=0)
                covers = keep & (rank[nbs].astype(np.int16)+1 == rank[h])
                nc = covers.sum(axis=0)
                count.update(no_simple=int((simple==0).sum()),lone=int((nk==1).sum()),
                             lone_nonsimple=int(((nk==1)&(simple==0)).sum()),
                             no_cover=int((nc==0).sum()),
                             filtered=int((nr>nk).sum()),failed=int((nk==0).sum()),
                             raw_edges=int(nr.sum()),maximal_edges=int(nk.sum()))
                for j in np.flatnonzero(nk == 0):
                    x = dualwindow(H[h[j]])
                    z = dualwindow(H[rep[wit[cls[h[j]]]-1]])
                    cert = direct(kind,x,w)
                    dz = sum(leq(kind,lmult(t,z),w) for t in T)
                    assert leq(kind,x,z) and leq(kind,z,w) and dz > Lw
                    assert cert["degree_x"] == Lw and all(y[3]==Lw for y in cert["all_upward_maximal"])
                    print("COUNTEREXAMPLE",kind,cert,"witness",z,dz,flush=True)
                    failures += 1
                    return
                for j in np.flatnonzero((simple==0)&(nk==1)):
                    k = int(np.flatnonzero(keep[:,j])[0])
                    gap = int(rank[h[j]])-int(rank[nbs[k,j]])
                    score = (gap,int(nr[j]))
                    if (kind,shell) not in best or score > best[kind,shell][0]:
                        best[kind,shell] = (score,w,dualwindow(H[h[j]]),
                                            T[k],dualwindow(H[nbs[k,j]]),
                                            int(d[cls[nbs[k,j]]]))

stop = False
for shell in (5,6):
    for kind in ("B8","D8"):
        jobs = group_jobs(kind,shell)
        expected = sum(len(tops) for byL in jobs.values() for tops in byL.values())
        print("starting",kind,shell,expected,"tops",len(jobs),"right filters",flush=True)
        for K,byL in sorted(jobs.items()):
            if time.monotonic()-start > 245 or failures:
                stop = True
                break
            scan(kind,shell,K,byL)
        print("shell result",kind,shell,dict(stats[kind,shell]),"of",expected,
              "seconds",round(time.monotonic()-start,1),flush=True)
        if not stop:
            assert stats[kind,shell]["tops"] == expected
            completed.append((kind,shell))
        if stop:
            break
    if stop:
        break
print("complete shells",completed,"failures",failures)
for key,entry in sorted(best.items()):
    print("sole nonsimple survivor: (length gap, raw positive count), w, x,",
          "zero-based reflection, y, degree(y)",key,entry)
```
