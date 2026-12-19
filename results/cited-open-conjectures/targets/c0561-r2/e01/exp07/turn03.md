```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

def unrestricted(n,d,seconds):
    start = monotonic()
    N, k, bound = 1<<n, d+1, comb(n,d)
    layers = [[v for v in range(N) if v.bit_count()==j] for j in range(n+1)]
    index = {v:i for layer in layers for i,v in enumerate(layer)}
    # Pack the actual 2^k traces for each probe, with a carry bit between probes.
    width = (1<<k)+1
    probes = layers[k]
    starts = sum(1<<(i*width) for i in range(len(probes)))
    ends = starts << (width-1)
    cov = [0]*N
    for i,s in enumerate(probes):
        subs = [0]
        for x in range(n):
            if s>>x&1: subs += [u|(1<<x) for u in subs]
        tb = {u:1<<(i*width+j) for j,u in enumerate(subs)}
        for v in range(N):
            cov[v] |= tb[v&s]
    def shattered(c): return bool((c+starts)&ends)
    tables = []
    for layer in layers:
        tab = []
        for off in range(0,len(layer),6):
            row = [0]
            for v in layer[off:off+6]: row += [z|cov[v] for z in row]
            tab.append(row)
        tables.append(tab)

    @lru_cache(maxsize=6000)
    def coverage(j,mask):
        z = 0
        while mask:
            i = ((mask & -mask).bit_length()-1)//6
            part = (mask>>(6*i))&63
            z |= tables[j][i][part]
            mask ^= part<<(6*i)
        return z

    @lru_cache(None)
    def orderdata(rotation):
        coords = [(v+rotation)%n for v in range(n)]
        key = [sum(((v>>x)&1)<<i for i,x in enumerate(coords)) for v in range(N)]
        seq = [sorted(layer,key=key.__getitem__) for layer in layers]
        pref, hcov = [], []
        for layer in seq:
            pm, pc = [0], [0]
            for v in layer:
                pm.append(pm[-1] | (1<<index[v]))
                pc.append(pc[-1] | cov[v])
            pref.append(pm)
            hcov.append(pc)
        return seq,pref,hcov,coords

    @lru_cache(None)
    def shadow(rotation,h,j):
        seq,_,_,coords = orderdata(rotation)
        pos = {v:i for i,v in enumerate(seq[h],1)}
        birth, masks = {}, [0]*(len(seq[h])+1)
        for v in layers[j]:
            y = v
            for x in coords:
                if y.bit_count()==h: break
                y |= 1<<x
            b = pos[y]
            birth[v] = b
            masks[b] |= 1<<index[v]
        for b in range(1,len(masks)): masks[b] |= masks[b-1]
        return birth,masks

    triples = [(h,j,r) for r,j,h in combinations(range(1,n),3)
               if max(len(layers[t]) for t in (h,j,r))>bound]
    triples.sort(key=lambda p:(p[0]-p[2],abs(2*p[1]-n),p))
    # Three cyclic chunks are Xp,Yq,Z, of lengths >=2,>=2,>=1.
    splits = [(u,v) for u in range(2,n-2) for v in range(u+2,n)]
    splits.sort(key=lambda uv:max(uv[0],uv[1]-uv[0],n-uv[1]))
    pairs = cuttriples = safe_boxes = hits = finished = 0
    for h,j,r in triples:
        for u,v in splits:
            if monotonic()-start>seconds:
                print("TIME CUT; next rank triple and rotations", (h,j,r),(0,u,v))
                print("completed rank/order cases, size-eligible (a,b), size-eligible (a,b,c), shattered boxes, hits",
                      finished,pairs,cuttriples,safe_boxes,hits, flush=True)
                return
            seqH,PH,CH,_ = orderdata(0)
            seqM,PM,_,_ = orderdata(u)
            seqL,PL,_,_ = orderdata(v)
            H,J,R = map(lambda t:len(layers[t]),(h,j,r))
            bm,shm = shadow(0,h,j)
            br,shr = shadow(0,h,r)
            bj,sjr = shadow(u,j,r)
            aa = np.arange(1,H+1,dtype=np.int16)[:,None]
            mid = (aa < np.array([bm[x] for x in seqM[j]])).cumsum(axis=1,dtype=np.int16)
            bh = np.array([br[x] for x in seqL[r]])
            bmid = np.array([bj[x] for x in seqL[r]])
            hist = np.zeros((H+2,J+2),dtype=np.int16)
            np.add.at(hist,(bh,bmid),1)
            avail = hist[::-1,::-1].cumsum(0,dtype=np.int16).cumsum(1,dtype=np.int16)[::-1,::-1][2:,2:]
            need = np.maximum(1,bound+1-aa-mid)
            ok = (mid>0)&(avail>=need)
            if ok.any():
                # At fixed upper and middle cutoff, the retained family only grows
                # with c. Find the first c with three ranks occupied and size > bound.
                remain = np.where(ok,need,30000).astype(np.int16)
                C = np.zeros((H,J),dtype=np.int16)
                for c,(i,t) in enumerate(zip(bh,bmid),1):
                    q = remain[:i-1,:t-1]
                    q -= 1
                    np.copyto(C[:i-1,:t-1],c,where=q==0)
                assert np.array_equal(C>0,ok)
                good = C[ok].astype(np.int64)
                pairs += good.size
                cuttriples += int((R+1-good).sum())
                # A whole box is impossible if its common mandatory subfamily
                # shatters a probe. Otherwise bisect down to single cutoff pairs.
                def visit(a,A,b,B):
                    nonlocal hits,safe_boxes
                    sub = C[a-1:A,b-1:B]
                    rows = np.flatnonzero(sub.any(axis=1))
                    if not len(rows): return
                    cols = np.flatnonzero(sub.any(axis=0))
                    A,a = a+int(rows[-1]),a+int(rows[0])
                    B,b = b+int(cols[-1]),b+int(cols[0])
                    c = int(np.min(sub,initial=R+1,where=sub!=0))
                    ch = CH[h][a]
                    mm = PM[j][b] & ~shm[A]
                    lm = PL[r][c] & ~(shr[A]|sjr[B])
                    if (shattered(ch) or shattered(ch|coverage(j,mm)) or
                        shattered(ch|coverage(j,mm)|coverage(r,lm))):
                        safe_boxes += 1
                        return
                    if a==A and b==B:
                        F = seqH[h][:a]+[x for x in seqM[j][:b] if bm[x]>a]+[
                            x for x in seqL[r][:c] if br[x]>a and bj[x]>b]
                        assert len(F)>bound
                        assert all(x&y not in (x,y) for x,y in combinations(F,2))
                        assert all(len({x&s for x in F})<1<<k for s in probes)
                        hits += 1
                        print("VERIFIED",n,d,(0,u,v),(h,j,r),(a,b,c),len(F),flush=True)
                        return
                    if A-a>=B-b:
                        m = (a+A)//2
                        visit(a,m,b,B); visit(m+1,A,b,B)
                    else:
                        m = (b+B)//2
                        visit(a,A,b,m); visit(a,A,m+1,B)
                visit(1,H,1,J)
            finished += 1
        if h-r==2:
            print("finished all rotations for",n,d,(h,j,r),"cumulative eligible, hits",cuttriples,hits,flush=True)
    print("ALL UNRESTRICTED",n,d,"rank triples, splits",len(triples),len(splits),
          "cases, eligible (a,b), eligible (a,b,c), shattered boxes, hits",
          finished,pairs,cuttriples,safe_boxes,hits,"seconds",round(monotonic()-start,1),flush=True)

t0 = monotonic()
unrestricted(10,4,255)
if monotonic()-t0<220:
    unrestricted(11,4,275-(monotonic()-t0))
```
