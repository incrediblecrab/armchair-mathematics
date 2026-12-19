```python
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

def search(m):
    R, end = 2*m+1, m+1
    A,C = np.triu_indices(end+1)
    dtype = np.int64 if m<=32 else object
    pref = np.zeros((end+1,R),dtype=dtype)
    V = np.full((end,R),-1,dtype=np.int16)
    for r in range(R):
        for p in range(max(0,r-m),r//2+1):
            e,s = m-r+p,r-2*p
            pref[p+1,r] = comb(m,p)*comb(m-p,e)*(1<<s)
            V[p,r] = m-max(p,e)+min(p,e,s)
    pref = pref.cumsum(axis=0)
    mx = np.full((end+1,end+1,R),-1,dtype=np.int16)
    for l in range(end):
        mx[l,l+1:] = np.maximum.accumulate(V[l:],axis=0)
    intervals = [(C,np.full_like(C,end)),(A,C),(np.zeros_like(A),A)]
    W,VV,L,E = [],[],[],[]
    ranks = np.arange(R)
    for l,u in intervals:
        W.append(pref[u]-pref[l])
        VV.append(mx[l,u])
        p = np.maximum(l[:,None],np.maximum(0,ranks-m))
        exists = (p<u[:,None]) & (2*p<=ranks)
        L.append(np.where(exists,p,3*m))
        E.append(m-ranks+p)
    order = (0,0,1,2,2)

    def upper(w,legal):
        cur = np.where(legal[0],w[0],-1)
        for g in order[1:]:
            prev = np.maximum.accumulate(cur,axis=1)[:,:-1]
            cur = np.full_like(cur,-1)
            cur[:,1:] = np.where((prev>=0)&legal[g][:,1:],prev+w[g][:,1:],-1)
        return cur.max(axis=1)

    @lru_cache(None)
    def goal(k,h):
        u,w = k-2*h,m-k+h
        triples = [(f,z,v) for f in range(h+1) for z in range(h-f+1)
                   for v in range(u+1)]
        f,z,v = np.array(triples,dtype=np.int16).T
        return f,z,h-f-z,f+v+w,z+u-v+w,(1<<len(triples))-1

    @lru_cache(80000)
    def mask(k,h,r,lo,hi):
        if lo>=hi: return 0
        f,z,q,cap_p,cap_e,_ = goal(k,h)
        p = np.maximum(np.maximum(f,z+r-m),lo)
        # Least p satisfying the lower limits is simultaneously best
        # for all upper limits. The mixed-pair requirement implies that
        # the two signed deficits on untouched pairs sum to at most w.
        ok = (p<hi)&(2*p<=r-q)&(p<=cap_p)&(m-r+p<=cap_e)
        return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")

    def hs(k):
        top = k//2
        return tuple(dict.fromkeys([top,top//2,0]+list(range(top,-1,-1))))

    @lru_cache(10000)
    def ints(bits):
        out = []
        while bits:
            b = bits & -bits
            out.append(b.bit_length()-1)
            bits -= b
        return tuple(out)

    def bitset(b):
        return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

    # Count (d,a,c,x) passing the exact ordered-rank size upper bound,
    # distinct search nodes, shattered-probe cuts, unmarked survivors,
    # and marker thresholds tested. A cut rejects every tuple retaining
    # the small collection of rank slices that already shatters the probe.
    stats = [0]*5
    for d in range(4,m):
        k,B = d+1,comb(2*m+1,d)
        legal0 = [v<=d for v in VV]
        idx = np.flatnonzero(upper(W,legal0)>B)
        if not len(idx): continue
        w0,v0,l0,e0 = ([z[idx] for z in group] for group in (W,legal0,L,E))
        cases = {}
        for x in range(k+1):
            legal = [vv & ((lp>m-k+x)|(ep>m-x)) for vv,lp,ep in zip(v0,l0,e0)]
            for j in np.flatnonzero(upper(w0,legal)>B):
                stats[0] += 1
                masks = tuple(bitset(z[j]) for z in legal)
                cases.setdefault(int(idx[j]),set()).add(tuple(masks[g] for g in order))

        for row,starts in cases.items():
            a,c = int(A[row]),int(C[row])
            limits = [(c,end),(a,c),(0,a)]
            w = [[int(v) for v in z[row]] for z in W]
            todo = list(starts)
            seen = set()
            while todo:
                allowed = todo.pop()
                if allowed in seen: continue
                seen.add(allowed)
                stats[1] += 1
                # Recover the largest feasible candidate at this node.
                prev = [(0,())]*R
                for pos,g in enumerate(order):
                    cur = [(-1,())]*R
                    best = (-1,())
                    for r in ints(allowed[pos]):
                        old = prev[r-1] if r else ((0,()) if pos==0 else (-1,()))
                        if old[0]>=0:
                            cur[r] = (old[0]+w[g][r],old[1]+(r,))
                    for r,item in enumerate(cur):
                        if item[0]>best[0]: best = item
                        cur[r] = best
                    prev = cur
                N,rr = prev[-1]
                if N<=B: continue
                active = [i for i,g in enumerate(order) if w[g][rr[i]]]
                def slices(k,h):
                    return [mask(k,h,rr[i],*limits[order[i]]) for i in active]
                for h in hs(k):
                    full = goal(k,h)[-1]
                    mm = slices(k,h)
                    whole = 0
                    for y in mm: whole |= y
                    if whole!=full: continue
                    keep = list(range(len(mm)))
                    for j in sorted(keep,key=lambda v:mm[v].bit_count()):
                        other = 0
                        for z in keep:
                            if z!=j: other |= mm[z]
                        if other==full: keep.remove(j)
                    for j in keep:
                        i = active[j]
                        # On unmarked probes the same rank in either
                        # position of this band contributes identical traces.
                        todo.append(tuple(b & ~(1<<rr[i]) if g==order[i] else b
                                          for b,g in zip(allowed,order)))
                    stats[2] += 1
                    break
                else:
                    stats[3] += 1
                    for t in range(a,c+1):
                        stats[4] += 1
                        cert = []
                        for h in hs(d):
                            full = goal(d,h)[-1]
                            bitm = [0,0]
                            for i in active:
                                if i==2:
                                    bitm[0] |= mask(d,h,rr[i],a,t)
                                    bitm[1] |= mask(d,h,rr[i],t,c)
                                else:
                                    bitm[int(i in (0,3))] |= mask(d,h,rr[i],*limits[order[i]])
                            if bitm==[full,full]: break
                            b = int(bitm[0]==full)
                            holes = full ^ bitm[b]
                            cert.append((h,b,(holes & -holes).bit_length()-1))
                        else:
                            uc = []
                            for h in hs(k):
                                missing = goal(k,h)[-1]
                                for sm in slices(k,h): missing &= ~sm
                                assert missing
                                uc.append((h,(missing & -missing).bit_length()-1))
                            print("WIN m,d,ranks,a,b,t,N,B; missing trace indices:",
                                  m,d,rr,a,c-1,t,N,B,uc,cert,flush=True)
                            return True
                    # Marked failure only excludes identical active ranks
                    # in their prescribed positions (not whole bands).
                    for i in active:
                        child = list(allowed)
                        child[i] &= ~(1<<rr[i])
                        todo.append(tuple(child))
        mask.cache_clear()
        goal.cache_clear()
    print("EXHAUSTED m",m,"d=4..",m-1,"counts",stats,flush=True)
    return False

start = monotonic()
for m in [22,32,36,40,48,*range(13,22),*range(23,32),33,34,35,37,38,39]:
    if search(m): break
    if monotonic()-start>235:
        print("Completed-m cutoff.",flush=True)
        break
```
