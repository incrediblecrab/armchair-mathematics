```python
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

start = monotonic()

@lru_cache(128)
def probe(m,k,h):
    u,w = k-2*h,m-k+h
    triples = [(f,z,v) for f in range(h+1) for z in range(h-f+1) for v in range(u+1)]
    f,z,v = np.array(triples,dtype=np.int16).T
    return triples,f,z,h-f-z,f+v+w,z+u-v+w,(1<<len(triples))-1

@lru_cache(30000)
def trace(m,k,h,r,lo,hi):
    if lo==hi: return 0
    _,f,z,q,P,E,_ = probe(m,k,h)
    p = np.maximum(lo,np.maximum(f,z+r-m))
    ok = (p<hi)&(2*p<=r-q)&(p<=P)&(m-r+p<=E)
    return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")

def first_hole(m,k,h,mask):
    triples,*_,goal = probe(m,k,h)
    holes = goal ^ mask
    assert holes
    return triples[(holes & -holes).bit_length()-1]

# Audit the size-positive m=48 example: count actual labeled traces, not just
# trace types, on the explicit probe S={1,...,47}, pairing consecutive coordinates.
m,k,h = 48,47,23
masks = [trace(m,k,h,r,7,49) for r in (46,50)]
triples,*_,full = probe(m,k,h)
for name,mask in zip(("rank 46","rank 50","union"),[*masks,masks[0]|masks[1]]):
    count = sum(comb(h,f)*comb(h-f,z)*(1<<(h-f-z))*comb(k-2*h,v)
                for i,(f,z,v) in enumerate(triples) if mask>>i & 1)
    print("m=48, p>=7,",name,"distinct traces:",count,"out of",1<<k,
          "first missing type:",None if mask==full else first_hole(m,k,h,mask),flush=True)

def run(m):
    R,end = 2*m+1,m+1
    r = np.arange(R)
    w = np.zeros((end,R),dtype=object)
    v = np.full((end,R),-1,dtype=np.int16)
    for j in range(R):
        for p in range(max(0,j-m),j//2+1):
            e,s = m-j+p,j-2*p
            w[p,j] = comb(m,p)*comb(m-p,e)*(1<<s)
            v[p,j] = m-max(p,e)+min(p,e,s)
    I,J = np.triu_indices(end+1)
    ix = np.full((end+1,end+1),-1,dtype=np.int32)
    ix[I,J] = np.arange(len(I))
    pref = np.vstack((np.zeros((1,R),dtype=object),w.cumsum(axis=0)))
    W = pref[J]-pref[I]
    values,inv = np.unique(W,return_inverse=True)
    inv = inv.reshape(W.shape)
    low = np.maximum(I[:,None],np.maximum(0,r-m))
    low = np.where((low<J[:,None])&(2*low<=r),low,3*m).astype(np.int16)
    V = np.full(W.shape,-1,dtype=np.int16)
    for i in range(end):
        V[ix[i,i+1:]] = np.maximum.accumulate(v[i:],axis=0)
    head,tail = ix[0,:],ix[:,end]
    neg = -(1<<60)
    def pair_before(z):
        out = np.full_like(z,neg)
        out[:,1:] = np.maximum.accumulate(z[:,:-1],axis=1)
        out[:,1:] = np.maximum.accumulate((z+out)[:,:-1],axis=1)
        return out
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

    totals = [0]*5  # packed cuts, other unmarked cuts, unmarked survivors, t tests, wins
    for d in range(4,m):
        if monotonic()-start>272:
            print("PARTIAL m",m,"completed d=4..",d-1,"counts",totals,flush=True)
            return None
        k,B = d+1,comb(2*m+1,d)
        # Exact safe upper filter: round each weight UP in units of 2**shift.
        # A capped term already exceeds the scaled target on its own.
        shift = max(0,B.bit_length()-48)
        b = B>>shift
        scaled = np.array([min(b+1,(int(y)+(1<<shift)-1)>>shift)
                           for y in values],dtype=np.int64)[inv]
        allowed = V<=d
        wt = np.where(v<=d,w,0)
        tails = np.vstack((wt[::-1].cumsum(axis=0)[::-1],np.zeros((1,R),dtype=object)))
        cases = {}
        for x in range(k+1):
            # Missing transversal weight x requires every occupied profile
            # of rank r to have p > min(m-k+x,r-x).
            floor = np.minimum(m-k+x,r-x)
            potential = tails[np.clip(floor+1,0,end),r]
            if sum(sorted(potential,reverse=True)[:5])<=B: continue
            legal = allowed & (low>floor)
            z = np.where(legal,scaled,neg)
            left = pair_before(z[tail])
            right = pair_before(z[head,::-1])[:,::-1]
            viable = np.flatnonzero((z+left[J]+right[I]).max(axis=1)>b)
            for row in viable:
                groups = [tail[J[row]],tail[J[row]],row,head[I[row]],head[I[row]]]
                cases.setdefault(int(row),set()).add(tuple(bits(legal[g]) for g in groups))
        for row,starts in cases.items():
            a,c = int(I[row]),int(J[row])
            limits = [(c,end),(c,end),(a,c),(0,a),(0,a)]
            wrow = [W[g].tolist() for g in (tail[c],tail[c],row,head[a],head[a])]
            todo,seen = list(starts),set()
            while todo:
                node = todo.pop()
                if node in seen: continue
                seen.add(node)
                prev = [(0,())]*(R+1)
                for i,zz in enumerate(node):
                    cur,best = [(-1,())],(-1,())
                    for j in range(R):
                        if (zz>>j)&1 and prev[j][0]>=0:
                            N = prev[j][0]+wrow[i][j]
                            if N>best[0]: best = (N,prev[j][1]+(j,))
                        cur.append(best)
                    prev = cur
                N,rr = prev[-1]
                if N<=B: continue
                active = [i for i in range(5) if wrow[i][rr[i]]]
                umcert = []
                for h in range(k//2,-1,-1):
                    full = probe(m,k,h)[-1]
                    mm = {i:trace(m,k,h,rr[i],*limits[i]) for i in active}
                    def union(ids):
                        out = 0
                        for i in ids: out |= mm[i]
                        return out
                    keep = active.copy()
                    covered = union(keep)
                    if covered!=full:
                        umcert.append((h,first_hole(m,k,h,covered)))
                        continue
                    for i in sorted(active,key=lambda i:mm[i].bit_count()):
                        rest = [j for j in keep if j!=i]
                        if union(rest)==full: keep = rest
                    for i in keep:
                        todo.append(tuple(y & ~(1<<rr[i]) if limits[j]==limits[i] else y
                                          for j,y in enumerate(node)))
                    totals[int(h!=k//2)] += 1
                    break
                else:
                    totals[2] += 1
                    for t in range(a,c+1):
                        totals[3] += 1
                        cert = []
                        for h in range(d//2+1):
                            full = probe(m,d,h)[-1]
                            mm = [0,0]
                            for i in active:
                                if i==2:
                                    mm[0] |= trace(m,d,h,rr[i],a,t)
                                    mm[1] |= trace(m,d,h,rr[i],t,c)
                                else:
                                    mm[int(i in (0,3))] |= trace(m,d,h,rr[i],*limits[i])
                            if mm==[full,full]: break
                            bit = int(mm[0]==full)
                            cert.append((h,bit,first_hole(m,d,h,mm[bit])))
                        else:
                            totals[4] += 1
                            print("WIN m,n,d,ranks,a,b,t,N,bound,unmarked holes,marked holes",
                                  m,R,d,rr,a,c-1,t,N,B,umcert,cert,flush=True)
                            return True
                    for i in active:
                        child = list(node)
                        child[i] &= ~(1<<rr[i])
                        todo.append(tuple(child))
    print("EXHAUSTED m",m,"d=4..",m-1,"counts",totals,flush=True)
    trace.cache_clear()
    probe.cache_clear()
    return False

for m in [*range(41,48),49,50,56,64,72,80,96,51,52,53,54,55]:
    if run(m) is not False: break
```
