```python
import sys
from pathlib import Path
work=Path("/tmp/slack9_kql8kiip")
sys.path.insert(0,str(work))
src=r'''
from s9 import *
from collections import Counter
import zlib, struct
from fractions import Fraction

def residual(p,q):
    return sum(a*comb(p+q,j) for j,a in enumerate((512,260,92,20)))

def fd(f,n):
    v=[f(n+j) for j in range(5)]
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

@lru_cache(None)
def bins(p,q):
    return tuple(tuple(comb(p,u)*comb(q,c) for c in range(5-u)) for u in range(5))

@lru_cache(None)
def profile(k):
    ids=np.flatnonzero(U+C<4) if k<0 else np.r_[anc[k],np.flatnonzero((U+C<4)&~G[anc[k]])]
    return Counter((T[j][0],T[j][2]) for j in ids)

def total(p,q,k):
    b=bins(p,q)
    return sum(a*b[u][c] for (u,c),a in profile(k).items())

@lru_cache(None)
def M(p,q): return max(products(p,q))

@lru_cache(None)
def inst(p0,q0,k):
    ids=scope(p0,q0,k)
    if ids is None: return None
    groups,g=merged(ids)
    cls=[Counter((T[j][0],T[j][2]) for j in group) for group in groups]
    return cls,g,groups

def gw(cls,p,q):
    b=bins(p,q)
    return [sum(n*b[u][c] for (u,c),n in a.items()) for a in cls]

def anchor(p,q,k):
    if k<0: return 0
    u,w,c=T[anc[k]]
    return bins(p,q)[u][c]

def peel_order(adj,w,order):
    rem=w.copy()
    live=sum(1<<j for j in order if rem[j])
    # Bit positions follow the supplied order
    m=len(order)
    idx={v:i for i,v in enumerate(order)}
    if not live: return []
    bits=[0]*m
    for v in range(m):
        bits[v]=int.from_bytes(np.packbits(adj[v,order],bitorder='little'),'little')
    live=sum(1<<idx[j] for j in order if rem[j])
    cv=[]
    while live:
        cand=live
        chosen=[]
        while cand:
            b=cand&-cand
            v=order[b.bit_length()-1]
            chosen.append(v)
            cand &= bits[v]
        t=min(rem[i] for i in chosen)
        for i in chosen:
            rem[i]-=t
            if rem[i]==0: live ^= 1<<idx[i]
        cv.append((t,tuple(chosen)))
    return cv

def varying(g,w,seed):
    rng=random.Random(seed)
    deg=g.sum(axis=1).tolist()
    # Integer exponents and integer jitter keep the generated ordering replayable.
    ep=[1,2,3,4][seed%4]
    ew=[1,2,3,4][(seed//4)%4]
    jitter=1+(seed//16)%8
    score=[Fraction((d+1)**ep*(256+jitter*rng.randrange(16)), a**ew) for d,a in zip(deg,w)]
    order=sorted(range(len(w)),key=lambda i:(score[i],i))
    return peel_order(g,w,order)

def cvbytes(cv):
    blob=bytearray()
    for a,h in cv:
        blob+=struct.pack('<QH',a,len(h))
        blob+=struct.pack('<'+'H'*len(h),*h)
    return bytes(blob)

def savecover(name,g,w,cv):
    cost=checkcover(g,w,cv)
    b=cvbytes(cv)
    from pathlib import Path
    dest=Path(__file__).parent/(name+'.z')
    dest.write_bytes(zlib.compress(b,9))
    return cost,len(cv),hashlib.sha256(b).hexdigest()
'''
(work/"s9b.py").write_text(src)
from s9b import *
for Q in (512,640,1024):
    print("q tail: q, forward differences of binom(q+8,4)-residual(q,q)",Q,
          fd(lambda q:comb(q+8,4)-residual(q,q),Q))
assert min(fd(lambda q:comb(q+8,4)-residual(q,q),640))>0
print("exact anchor scopes, raw counts by (u,c):")
for k in range(-1,10):
    print(k,sorted(profile(k).items()))
for p,q in [(2,2),(2,3)]:
    for k in range(-1,10):
        if k>=0 and not anchor(p,q,k): continue
        cls,g,h=inst(min(p,4),min(q,4),k)
        ww=gw(cls,p,q)
        best=(10**30,None,None)
        for mode in range(8):
            cv=peel(g,ww,mode)
            cost=sum(t for t,_ in cv)
            if cost<best[0]: best=cost,"peel:"+str(mode),cv
        if best[0]+anchor(p,q,k)>M(p,q):
            for seed in range(256):
                cv=varying(g,ww,seed)
                cost=sum(t for t,_ in cv)
                if cost<best[0]: best=cost,"vary:"+str(seed),cv
                if cost+anchor(p,q,k)<=M(p,q): break
        print("cover",p,q,k,best[1],savecover("cv_%d_%d_%d"%(p,q,k),g,ww,best[2]),
              "forced",anchor(p,q,k),flush=True)

# Rectangles clipped to p<=q. Pointwise evaluations only for rectangles
# not disposed of by the two monotone corner bounds.
def rawrect(k,pa,pb,qa,qb,leaves,uncovered):
    pb=min(pb,qb); qa=max(qa,pa)
    if pa>pb or qa>qb: return
    if k>=0 and not anchor(pb,qb,k): return
    if total(pb,qb,k)<=M(pa,qa):
        leaves.append((pa,pb,qa,qb))
    elif pa==pb and qa==qb: uncovered.append((pa,qa))
    elif pb-pa>=qb-qa:
        mid=(pa+pb)//2
        rawrect(k,pa,mid,qa,qb,leaves,uncovered)
        rawrect(k,mid+1,pb,qa,qb,leaves,uncovered)
    else:
        mid=(qa+qb)//2
        rawrect(k,pa,pb,qa,mid,leaves,uncovered)
        rawrect(k,pa,pb,mid+1,qb,leaves,uncovered)
for k in range(-1,10):
    leaves=[]; todo=[]
    rawrect(k,1,639,1,639,leaves,todo)
    print("raw pass",k,"rectangles",len(leaves),"uncovered",len(todo),
          "max q",max((q for p,q in todo),default=0),
          "smallest",todo[:5],flush=True)
```
