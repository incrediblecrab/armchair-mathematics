```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def extend_triangle(first=23, last=28):
    start = monotonic()
    cap = last + 1
    A = ((2,-1,0),(-2,2,-1),(0,-3,2))
    pts = [(1,1,1)]
    index = {pts[0]: 0}
    tr, par, words, lens = [], [-1], [b""], [0]
    for u,p in enumerate(pts):
        if lens[u] == cap:
            break
        row = []
        for s in range(3):
            h = tuple(p[j]-p[s]*A[j][s] for j in range(3))
            v = index.get(h)
            if v is None:
                v = len(pts)
                index[h] = v
                pts.append(h)
                par.append(u)
                words.append(words[u] + bytes([s]))
                lens.append(lens[u]+1)
            row.append(v)
        tr.append(row)
    N = len(pts)
    del pts,index
    def prod(a):
        u = 0
        for s in a:
            u = tr[u][s]
        return u
    def word(u):
        return "".join("abc"[s] for s in words[u]) or "e"
    inv = [prod(reversed(a)) for a in words]
    T = np.array(tr,dtype=np.int32)
    ell = np.array(lens,dtype=np.int32)
    bounds = np.searchsorted(ell,np.arange(cap+2)).tolist()
    D = np.zeros((N,cap),dtype=np.int32)
    parent = np.array(par,dtype=np.int32)
    tail = np.array([a[-1] if a else -1 for a in words],dtype=np.int8)
    cover_counts = {}
    for L in range(1,cap+1):
        ids = np.arange(bounds[L],bounds[L+1],dtype=np.int32)
        for s in range(3):
            us = ids[tail[ids]==s]
            ps = parent[us]
            D[us,0] = ps+1
            if L>1:
                D[us,1:L] = T[D[ps,:L-1]-1,s]+1
        assert np.all(ell[D[ids,:L]-1]<L)
        cover_counts[L] = int((ell[D[ids,:L]-1]==L-1).sum())
    print("triangle ab=4,bc=6,ac=2; lower lengths",first,last,
          "ball through upper length",cap,N,
          "cover pairs for these lower lengths",sum(cover_counts[L+1] for L in range(first,last+1)),
          "per upper layer",[(L,cover_counts[L]) for L in range(first+1,cap+1)],flush=True)

    def vertices(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    def idsfrom(m):
        a = np.frombuffer(m.to_bytes((m.bit_length()+7)//8,"little"),dtype=np.uint8)
        return np.flatnonzero(np.unpackbits(a,bitorder="little")).astype(np.int32)
    def maskof(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

    fixed = [1]
    for u in range(1,bounds[first]):
        L = lens[u]
        ds = D[u,:L]-1
        m = 1 << u
        for h in ds[ell[ds]==L-1]:
            m |= fixed[h]
        fixed.append(m)

    stamp = np.zeros(N,dtype=np.int32)
    epoch = 0
    def extend(I,s):
        nonlocal epoch
        epoch += 1
        stamp[I] = epoch
        R = T[I,s]
        return np.concatenate((I,R[stamp[R]!=epoch]))
    def subwords(u):
        I = np.array([0],dtype=np.int32)
        for s in words[u]:
            I = extend(I,s)
        return I
    @lru_cache(maxsize=512)
    def large_ideal(u):
        I = subwords(u)
        a = np.zeros(u+1,dtype=bool)
        a[I] = True
        return maskof(a)
    def ideal(u):
        return fixed[u] if u<len(fixed) else large_ideal(u)
    def defects(I,u):
        L = lens[u]
        q = np.bincount(D[I,:L].ravel(),minlength=u+2)[1:]+ell[:u+1]-L
        assert q[u]==0 and q[I].min()==0
        return q
    def star(I,L,x):
        return tuple(map(int,I[np.any(D[I,:L]==x+1,axis=1)]))

    def certify(x,z,v):
        def independent_ideal(u):
            I = {0}
            for s in words[u]:
                I |= {tr[h][s] for h in I}
            return I
        I = independent_ideal(v)
        assert z in I and x in independent_ideal(z)
        adj = {u:set() for u in I}
        for u in I:
            a = words[u]
            ds = {prod(a[:j]+a[j+1:]) for j in range(len(a))}
            assert len(ds)==len(a) and ds<=I
            for h in ds:
                adj[h].add(u)
                adj[u].add(h)
        us = sorted(h for h in adj[x] if lens[h]>lens[x])
        assert len(adj[x])==lens[v]<len(adj[z])
        assert all(len(adj[h])==lens[v] for h in us)
        print("INDEPENDENT CERTIFICATE, J empty; reduced x,z,v",
              tuple(map(word,(x,z,v))),"lengths",tuple(lens[h] for h in (x,z,v)),
              "|I_v|",len(I),"degrees x,z",(len(adj[x]),len(adj[z])),
              "complete upward star",[(word(h),len(adj[h])) for h in us],flush=True)

    counts = {L:Counter() for L in range(first,last+1)}
    closest = None
    def test(w,I):
        nonlocal closest
        L = lens[w]
        C = counts[L]
        mult = 1+(inv[w]!=w)
        C["lower tops"] += mult
        q = defects(I,w)
        high = maskof(q>=2)
        if not high:
            return False
        C["tops containing defect >=2"] += mult
        zero = maskof(q==0)
        hits = {}
        while high:
            z = high.bit_length()-1
            iz = ideal(z)
            for x in vertices(iz & zero):
                hits[x] = z
            high &= ~iz
        C["zeros below defect >=2"] += mult*len(hits)
        seeds = []
        for x,z in hits.items():
            us = star(I,L,x)
            assert len(us)==L-lens[x]
            if any(q[h]>=2 for h in us):
                C["directly high"] += mult
                continue
            ds = {h for h in us if q[h]==1}
            if not ds:
                certify(x,z,w)
                return True
            seeds.append((x,z,ds,set(us)-ds))
        if not seeds:
            return False
        C["seed tops"] += mult
        C["seeds"] += mult*len(seeds)
        lo,hi = bounds[L+1:L+3]
        for v in lo+np.flatnonzero(np.any(D[lo:hi,:L+1]==w+1,axis=1)):
            v = int(v)
            Iv = subwords(v)
            Q = defects(Iv,v)
            simple = v in tr[w] or inv[v] in tr[inv[w]]
            C["simple extensions" if simple else "nonsimple extensions"] += mult*len(seeds)
            for x,z,ds,zs in seeds:
                assert Q[z]>=q[z]-1>=1
                if Q[x]:
                    continue
                C["source stays zero"] += mult
                us = set(star(Iv,L+1,x))
                assert ds|zs <= us
                new, = us-(ds|zs)
                k = sum(Q[h]>0 for h in ds)
                j = sum(Q[h]>0 for h in zs)
                score = (int(k+j+(Q[new]>0)),int(k),int(j),int(Q[new]),L)
                if closest is None or score<closest[0]:
                    closest = (score,tuple(map(word,(x,z,w,v))),
                               (int(q[z]),int(Q[z])),(word(new),int(Q[new])))
                if k:
                    continue
                C["all old detectors die"] += mult
                if j:
                    continue
                C["entire old star now zero"] += mult
                if not Q[new]:
                    certify(x,z,v)
                    return True
        return False

    def visit(u,I):
        L = lens[u]
        if L>=first and u<=inv[u]:
            if test(u,I):
                return True
        if L<last:
            for s,v in enumerate(tr[u]):
                if par[v]==u and (L+1<last or v<=inv[v]):
                    if visit(v,extend(I,s)):
                        return True
        return False

    lo,hi = bounds[first-1:first+1]
    for i,u in enumerate(range(lo,hi)):
        if visit(u,idsfrom(fixed[u])):
            return
        if (i+1)%1000==0:
            print("prefixes",i+1,"/",hi-lo,"elapsed",round(monotonic()-start,1),
                  "zeros below defect >=2",sum(c["zeros below defect >=2"] for c in counts.values()),
                  flush=True)
    total = sum(counts.values(),Counter())
    for L,C in counts.items():
        assert C["lower tops"]==bounds[L+1]-bounds[L]
        print("lower length",L,dict(C),flush=True)
    print("TOTAL",dict(total),"closest extension",closest,"elapsed",round(monotonic()-start,1),
          flush=True)

extend_triangle()
```
