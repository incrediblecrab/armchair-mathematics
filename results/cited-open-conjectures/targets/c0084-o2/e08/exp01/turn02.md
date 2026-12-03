```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def run(cap):
    start = monotonic()
    A = ((2,-1,0,0),(-1,2,-1,-1),(0,-2,2,0),(0,-1,0,2))
    sig = (3,1,2,0)
    points = [(1,1,1,1)]
    ids = {points[0]: 0}
    tr, par, last, words, length = [], [-1], [-1], [b""], [0]
    for u,p in enumerate(points):
        if length[u] == cap:
            break
        row = []
        for s in range(4):
            h = tuple(p[j]-A[j][s]*p[s] for j in range(4))
            k = ids.get(h)
            if k is None:
                k = len(points)
                ids[h] = k
                points.append(h)
                par.append(u)
                last.append(s)
                words.append(words[u] + bytes([s]))
                length.append(length[u]+1)
            row.append(k)
        tr.append(row)
    N = len(points)
    del points, ids
    def prod(seq):
        h = 0
        for s in seq:
            h = tr[h][s]
        return h
    def spell(u):
        return "".join("abcd"[s] for s in words[u]) or "e"
    inv = [prod(reversed(a)) for a in words]
    swap = [0]*N
    down, ideals, up = [()], [1], [[] for _ in range(N)]
    pad = np.zeros((N,cap), dtype=np.int32)
    covercount = 0
    for u in range(1,N):
        p,s = par[u],last[u]
        swap[u] = tr[swap[p]][sig[s]]
        ds = (p,) + tuple(tr[h][s] for h in down[p])
        assert len(set(ds)) == length[u] and all(h < u for h in ds)
        down.append(ds)
        pad[u,:len(ds)] = [h+1 for h in ds]
        mask = 1 << u
        for h in ds:
            up[h].append(u)
            if length[h]+1 == length[u]:
                mask |= ideals[h]
                covercount += 1
        ideals.append(mask)
    del down, par, last
    ell = np.asarray(length, dtype=np.int32)
    print("affine B3",cap,"ball",N,"all cover pairs",covercount,
          "setup seconds",round(monotonic()-start,1),flush=True)

    @lru_cache(maxsize=4096)
    def upmask(h):
        return sum(1 << k for k in up[h])
    def maskof(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    def vertices(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    def closure(m):
        out, maxima = 0,[]
        while m:
            h = m.bit_length()-1
            maxima.append(h)
            out |= ideals[h]
            m &= ~ideals[h]
        return out, maxima

    def certify(x,z,v):
        def subwords(u):
            I = {0}
            for s in words[u]:
                I |= {tr[h][s] for h in I}
            return I
        I = subwords(v)
        assert z in I and x in subwords(z)
        adj = {u:set() for u in I}
        for u in I:
            a = words[u]
            ds = {prod(a[:j]+a[j+1:]) for j in range(len(a))}
            assert len(ds) == len(a) and ds <= I
            for h in ds:
                adj[h].add(u)
                adj[u].add(h)
        star = sorted(h for h in adj[x] if length[h] > length[x])
        assert len(adj[x]) == length[v] < len(adj[z])
        assert all(len(adj[h]) == length[v] for h in star)
        print("INDEPENDENT CERTIFICATE: J empty; x,z,v",
              tuple(map(spell,(x,z,v))),"lengths",tuple(length[u] for u in (x,z,v)),
              "size",len(I),"degrees x,z",(len(adj[x]),len(adj[z])),
              "full upward star",[(spell(h),len(adj[h])) for h in star],flush=True)

    C = Counter()
    stage = {k:Counter() for k in ("simple","nonsimple")}
    survivors_hist = Counter()
    best, example = None,None
    for w in range(len(tr)):
        L = length[w]
        orbit = {w,inv[w],swap[w],inv[swap[w]]}
        if w != min(orbit):
            continue
        mult = len(orbit)
        C["lower tops"] += mult
        iw = ideals[w]
        a = np.frombuffer(iw.to_bytes((w+8)//8,"little"),dtype=np.uint8)
        I = np.flatnonzero(np.unpackbits(a,bitorder="little"))
        q = np.bincount(pad[I,:L].ravel(),minlength=w+2)[1:] + ell[:w+1] - L
        assert q[w] == 0 and q[I].min() == 0
        pos = maskof(q > 0)
        if pos:
            zero = maskof(q == 0)
            below = closure(pos)[0] & zero
            C["zero below positive"] += mult*below.bit_count()
            if below:
                hi, maxima = closure(maskof(q >= 2))
                elig = hi & below
                C["zero below high"] += mult*elig.bit_count()
                seeds = []
                for x in vertices(elig):
                    us = tuple(vertices(upmask(x) & iw))
                    assert len(us) == L-length[x]
                    if any(q[h] >= 2 for h in us):
                        C["directly high"] += mult
                        continue
                    ds = tuple(h for h in us if q[h] == 1)
                    zs = tuple(h for h in us if q[h] == 0)
                    z = next(h for h in maxima if (ideals[h] >> x)&1)
                    if not ds:
                        certify(x,z,w)
                        return
                    seeds.append((x,z,ds,zs))
                if seeds:
                    C["seed tops"] += mult
                    C["seeds"] += mult*len(seeds)
                    for v in up[w]:
                        if length[v] != L+1:
                            break
                        assert iw & ~ideals[v] == 0
                        kind = ("simple" if v in tr[w] or inv[v] in tr[inv[w]]
                                else "nonsimple")
                        sc = stage[kind]
                        sc["cover pairs with seed"] += mult
                        newI = ideals[v] ^ iw
                        cache = {}
                        def gain(h):
                            if h not in cache:
                                cache[h] = (upmask(h) & newI).bit_count()
                            return cache[h]
                        for x,z,ds,zs in seeds:
                            sc["extensions"] += mult
                            nx = upmask(x) & newI
                            if nx.bit_count() != 1:
                                continue
                            sc["x stays zero"] += mult
                            new = nx.bit_length()-1
                            det = tuple(gain(h) for h in ds)
                            zeroes = tuple(gain(h)-1 for h in zs)
                            assert min(zeroes,default=0) >= 0
                            k = sum(t > 0 for t in det)
                            j = sum(t > 0 for t in zeroes)
                            qnew = (upmask(new) & ideals[v]).bit_count()+length[new]-L-1
                            assert qnew >= 0
                            survivors_hist[k] += mult
                            if k < len(ds):
                                sc["at least one old detector dies"] += mult
                            if k == 0:
                                sc["all old detectors die"] += mult
                                if j == 0:
                                    sc["entire old upward star now zero"] += mult
                                    if qnew == 0:
                                        certify(x,z,v)
                                        return
                            score = (k+j+(qnew>0),k,j,int(qnew),L,-len(ds))
                            if best is None or score < best:
                                best = score
                                example = dict(w=spell(w),v=spell(v),x=spell(x),z=spell(z),
                                     kind=kind,qwz=int(q[z]),qvz=int(q[z])+gain(z)-1,
                                     old_detectors=[(spell(h),t) for h,t in zip(ds,det)],
                                     old_zeros=[(spell(h),t) for h,t in zip(zs,zeroes)],
                                     new=(spell(new),qnew))
        if w+1 == len(tr) or length[w+1] != L:
            if L >= 20 and L%2 == 0:
                print("through lower length",L,dict(C),
                      {k:dict(v) for k,v in stage.items()},
                      "seconds",round(monotonic()-start,1),flush=True)
    assert C["lower tops"] == len(tr)
    print("FINAL lower length <=",cap-1,dict(C),
          {k:dict(v) for k,v in stage.items()},
          "surviving old detector count when source stays zero",sorted(survivors_hist.items()),
          "closest",best,example,"seconds",round(monotonic()-start,1),flush=True)

run(42)
```
