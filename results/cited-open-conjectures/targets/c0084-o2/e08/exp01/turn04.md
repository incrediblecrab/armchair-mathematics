```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def triangle(first=29, last=31):
    t0 = monotonic()
    cap = last + 1
    A = ((2,-1,0),(-2,2,-1),(0,-3,2))
    pts = [(1,1,1)]
    lookup = {pts[0]: 0}
    tr, parent, words, lens = [], [-1], [b""], [0]
    for u,p in enumerate(pts):
        if lens[u] == cap:
            break
        row = []
        for s in range(3):
            h = tuple(p[j]-p[s]*A[j][s] for j in range(3))
            v = lookup.get(h)
            if v is None:
                v = len(pts)
                lookup[h] = v
                pts.append(h)
                parent.append(u)
                words.append(words[u]+bytes([s]))
                lens.append(lens[u]+1)
            row.append(v)
        tr.append(row)
    N = len(pts)
    del pts, lookup
    def prod(a):
        u = 0
        for s in a:
            u = tr[u][s]
        return u
    def spell(u):
        return "".join("abc"[s] for s in words[u]) or "e"
    inv = [prod(reversed(a)) for a in words]
    T = np.array(tr,dtype=np.int32)
    ell = np.array(lens,dtype=np.int32)
    bounds = np.searchsorted(ell,np.arange(cap+2)).tolist()
    D = np.zeros((N,cap),dtype=np.int32)
    pa = np.array(parent,dtype=np.int32)
    tail = np.array([a[-1] if a else -1 for a in words],dtype=np.int8)
    cover = {}
    for L in range(1,cap+1):
        ids = np.arange(bounds[L],bounds[L+1],dtype=np.int32)
        for s in range(3):
            us = ids[tail[ids]==s]
            ps = pa[us]
            D[us,0] = ps+1
            if L>1:
                D[us,1:L] = T[D[ps,:L-1]-1,s]+1
        ds = D[bounds[L]:bounds[L+1],:L]-1
        assert np.all(ell[ds]<L)
        if L>first:
            i,j = np.nonzero(ell[ds]==L-1)
            lower = ds[i,j]-bounds[L-1]
            o = np.argsort(lower,kind="stable")
            starts = np.concatenate(([0],np.cumsum(np.bincount(
                lower,minlength=bounds[L]-bounds[L-1]))))
            cover[L-1] = (starts,(i[o]+bounds[L]).astype(np.int32))
    print("Triangle (ab,bc,ac)=(4,6,2); exact upper-cover counts by lower length",
          [(L,len(cover[L][1])) for L in range(first,last+1)],flush=True)

    def vertices(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    def maskof(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    def idsfrom(m):
        a = np.frombuffer(m.to_bytes((m.bit_length()+7)//8,"little"),dtype=np.uint8)
        return np.flatnonzero(np.unpackbits(a,bitorder="little")).astype(np.int32)
    anchor = 22
    fixed = [1]
    for u in range(1,bounds[anchor+1]):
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
    @lru_cache(maxsize=256)
    def anchor_ids(u):
        return idsfrom(fixed[u])
    def subwords(u):
        if lens[u]<=anchor:
            return anchor_ids(u)
        a = words[u]
        h = u
        while lens[h]>anchor:
            h = parent[h]
        I = anchor_ids(h)
        for s in a[anchor:]:
            I = extend(I,s)
        return I
    @lru_cache(maxsize=768)
    def large_ideal(u):
        a = np.zeros(u+1,dtype=bool)
        a[subwords(u)] = True
        return maskof(a)
    def ideal(u):
        return fixed[u] if u<len(fixed) else large_ideal(u)
    def defects(I,u):
        L = lens[u]
        q = np.bincount(D[I,:L].ravel(),minlength=u+2)[1:]+ell[:u+1]-L
        assert q[u]==0 and q[I].min()==0
        return q
    def star(I,L,x):
        return set(map(int,I[np.any(D[I,:L]==x+1,axis=1)]))

    def verify(x,z,v):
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
        return (len(I),len(adj[x]),len(adj[z]),[(spell(h),len(adj[h])) for h in us])
    def certify(x,z,v):
        size,dx,dz,us = verify(x,z,v)
        assert dx==lens[v]<dz and all(d==dx for h,d in us)
        print("COUNTEREXAMPLE J empty; reduced x,z,v",tuple(map(spell,(x,z,v))),
              "lengths",tuple(lens[h] for h in (x,z,v)),"size",size,
              "degrees x,z",dx,dz,"complete upward star",us,flush=True)

    counts = {L:Counter() for L in range(first,last+1)}
    stages = {"simple":Counter(),"nonsimple":Counter()}
    hist = Counter()
    best = {}
    def test(w,I):
        L = lens[w]
        C = counts[L]
        mult = 1+int(inv[w]!=w)
        C["lower tops"] += mult
        q = defects(I,w)
        high = maskof(q>=2)
        if not high:
            return False
        zero = maskof(q==0)
        hits = {}
        while high:
            z = high.bit_length()-1
            iz = ideal(z)
            for x in vertices(iz & zero):
                hits[x] = z
            high &= ~iz
        C["zeros below high"] += mult*len(hits)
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
            seeds.append((x,z,ds,us-ds))
        if not seeds:
            return False
        C["seeds"] += mult*len(seeds)
        C["seed tops"] += mult
        starts,vs = cover[L]
        j = w-bounds[L]
        for vv in vs[starts[j]:starts[j+1]]:
            v = int(vv)
            Iv = subwords(v)
            Q = defects(Iv,v)
            kind = "simple" if v in tr[w] or inv[v] in tr[inv[w]] else "nonsimple"
            B = stages[kind]
            B["covers of seed tops"] += mult
            B["extensions"] += mult*len(seeds)
            for x,z,ds,zs in seeds:
                assert Q[z]>=q[z]-1>=1
                if Q[x]:
                    continue
                B["zero preserved"] += mult
                us = star(Iv,L+1,x)
                assert ds|zs <= us
                new, = us-(ds|zs)
                k = sum(int(Q[h]>0) for h in ds)
                jbad = sum(int(Q[h]>0) for h in zs)
                hist[kind,k] += mult
                if k<len(ds):
                    B["some old detector dies"] += mult
                if not k:
                    B["all old detectors die"] += mult
                    if not jbad:
                        B["old star entirely zero"] += mult
                        if not Q[new]:
                            certify(x,z,v)
                            return True
                score = (k+jbad+int(Q[new]>0),k,jbad,int(Q[new]),-len(ds),L)
                if kind not in best or score<best[kind][0]:
                    best[kind] = (score,(x,z,w,v),int(q[z]),int(Q[z]),
                                  [(spell(h),int(Q[h])) for h in sorted(ds)],
                                  [(spell(h),int(Q[h])) for h in sorted(zs)],
                                  (spell(new),int(Q[new])))
        return False

    def visit(u,I):
        L = lens[u]
        if L>=first and u<=inv[u] and test(u,I):
            return True
        if L<last:
            for s,v in enumerate(tr[u]):
                if parent[v]==u and (L+1<last or v<=inv[v]):
                    if visit(v,extend(I,s)):
                        return True
        return False
    for i,u in enumerate(range(bounds[anchor],bounds[anchor+1])):
        if visit(u,anchor_ids(u)):
            return
        if (i+1)%500==0:
            print("anchor prefixes",i+1,"/",bounds[anchor+1]-bounds[anchor],
                  "processed lower tops",sum(c["lower tops"] for c in counts.values()),
                  "seeds",sum(c["seeds"] for c in counts.values()),
                  "seconds",round(monotonic()-t0,1),flush=True)
    for L,C in counts.items():
        assert C["lower tops"]==bounds[L+1]-bounds[L]
        print("length",L,dict(C),flush=True)
    print("stages", {k:dict(B) for k,B in stages.items()},
          "surviving old detector multiplicities",sorted(hist.items()),flush=True)
    for kind,(score,(x,z,w,v),qwz,qvz,ds,zs,new) in best.items():
        print(kind,"near miss x,z,w,v",tuple(map(spell,(x,z,w,v))),
              "q_w(z),q_v(z)",qwz,qvz,
              "old defect-one neighbors with final defects",ds,
              "old zero neighbors with final defects",zs,"new neighbor",new,
              "independent |I_v|,d_v(x),d_v(z),full upward star",verify(x,z,v),flush=True)

triangle()
```
