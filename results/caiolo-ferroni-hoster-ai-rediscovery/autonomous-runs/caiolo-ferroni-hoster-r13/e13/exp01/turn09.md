```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
from hashlib import sha256
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

start = monotonic()

def deadline():
    if monotonic()-start > 268:
        raise TimeoutError

def run(r, checkpoint=False):
    L, k = r-1, (r-1)//2
    m = k+1
    nw = (factorial(L+3).bit_length()+120+64)//64
    W = 64*nw
    mask = (1<<W)-1
    stat = [0,0,0]

    # Assign independent U[0,1] labels and use block maxima. A_j and N_j
    # are the j-th moments of the last maximum for stable descents ending
    # in an ascent, and for all stable descents, respectively. Multiply
    # both moments by (v+j)!/(j! prod_i d_i!) to obtain integer polynomials.
    # Appending a size-d block integrates its density d*x^(d-1). Crucially
    # this needs only moment j+d, not the distribution over all positions.
    @cache
    def constants(v,d):
        return [(comb(v+d+j,v),comb(j+d-1,d-1)) for j in range(121-v-d)]

    def step(A,N,v,d,cap):
        u=N[0]
        a,n=[],[]
        for (c,h),x,y in zip(constants(v,d)[:cap+1],A[d:],N[d:]):
            b=h*(c*u-y)
            a.append(b)
            n.append(b+((h*x)<<W))
        return a,n

    @cache
    def final_weights(v):
        return tuple(comb(v+t,v) for t in range(121-v))

    def last(N,v,t):
        return final_weights(v)[t]*N[0]-N[t]

    def nextcap(cap,d,e):
        return min(cap-d,8 if e==3 else 40 if e==2 else 120)

    def sample(pos):
        A=[0]*121
        N=[1]+[0]*120
        e=v=0
        cap=120
        for i in range(L):
            d=1+pos.count(i)
            e+=d-1
            cap=nextcap(cap,d,e)
            if cap<L-i+1: return []
            A,N=step(A,N,v,d,cap)
            v+=d
        return [last(N,v,t) for t in sorted({2,cap})]

    if checkpoint:
        # Independently insert blocks by positions in a permutation.
        for ds in ((1,1,1,1),(3,1,2,1),(1,3,1,2),(1,1,1,4)):
            A=[0]*121
            N=[1]+[0]*120
            a,b=[1],[0]
            v=0
            for d in ds:
                A,N=step(A,N,v,d,120-v-d)
                c=list(accumulate(x+y for x,y in zip(a,b)))
                f=list(accumulate(a))
                hs=[comb(j+d-1,d-1) for j in range(v+1)]
                a,b=([0]*d+[h*x for h,x in zip(hs,c)],
                     [0]*d+[(h*(f[-1]-x))<<W for h,x in zip(hs,f)])
                v+=d
            c=list(accumulate(x+y for x,y in zip(a,b)))
            for t in range(2,12):
                assert last(N,v,t)==sum(x*comb(j+t-1,j) for j,x in enumerate(c))
        print("integer moment recurrence matches independent order counts",flush=True)
        return

    samples=[(),(0,),(L-1,),(0,L-1),(0,0),(L-1,L-1),(L-1,)*3,
             (0,L-2,L-1),(0,max(0,L-37),max(0,L-6)),
             (L//2,max(L//2,L-28),L-4),(L//4,L-19,L-5),
             (L//3,L-12,L-3),(L//5,L-25,L-7)]
    S=list(dict.fromkeys(y for p in samples for y in sample(p)))
    ref=S[0]
    col=np.array([((ref>>(i*W))&mask).bit_length() for i in range(m)],dtype=np.int32)
    assert min(col)>0
    cols=col.tolist()
    bits=21
    B=1<<bits
    depth=5
    assert 2*depth*m*B*B < (1<<53)

    def limb(x,shift):
        return ((x>>shift) if shift>=0 else (x<<-shift)) & (B-1)

    class Signs:
        def __init__(self,pts):
            self.pts=pts
            # At a/2^p use the integer functional with coefficients
            # (-a)^i * 2^(p*(k-i)). Apply a common dyadic column scaling.
            arr=[[] for _ in range(depth)]
            for a,p in pts:
                ts=[(a**i)<<(p*(k-i)) for i in range(m)]
                ex=max(c+x.bit_length() for c,x in zip(cols,ts) if x)
                for h in range(depth):
                    arr[h].append([(-1 if i&1 else 1)*limb(x,ex-c-bits*(h+1))
                                   for i,(x,c) in enumerate(zip(ts,cols))])
            self.t=[np.asarray(z,dtype=np.float64).T.copy() for z in arr]

        def __call__(self,ys):
            # Each integer is packed with exactly nw 64-bit limbs per
            # coefficient. Extract leading limbs after positive scalings.
            data=b"".join(y.to_bytes(8*nw*m,"little") for y in ys)
            a=np.frombuffer(data,dtype="<u8").reshape(len(ys),m,nw)
            ix=nw-1-(a[:,:,::-1]!=0).argmax(axis=2)
            ri=np.arange(len(ys))[:,None]
            ci=np.arange(m)[None,:]
            high=a[ri,ci,ix]
            assert np.all(high[:,0]) and np.all(high[:,-1])
            ex=np.where(high!=0,64*ix+np.frexp(high.astype(np.float64))[1],-10000)
            row=(ex-col).max(axis=1)
            raw=row[:,None]+col[None,:]
            mats=[]
            pend=np.ones((len(ys),len(self.pts)),dtype=bool)
            out=np.zeros(pend.shape,dtype=np.int8)
            rem=np.zeros(pend.shape,dtype=np.float64)
            for h in range(depth):
                sh=raw-bits*(h+1)
                i=sh//64
                b=(sh%64).astype(np.uint64)
                def get(j):
                    return np.where((j>=0)&(j<nw),a[ri,ci,j.clip(0,nw-1)],np.uint64(0))
                block=((get(i)>>b)|(get(i+1)<<(np.uint64(64)-b)))&np.uint64(B-1)
                mats.append(block.astype(np.float64))
                js=np.flatnonzero(pend.any(axis=0))
                val=np.where(pend[:,js],rem[:,js]*B,0.0)
                for u in range(h+1):
                    val+=mats[u]@self.t[h-u][:,js]
                # All retained dot products are exact binary64 integers.
                # Tail after digit h is bounded by
                # m*(B-1)^2 sum_{l>=1}(h+l+1)/B^l < m*(h+2)*B.
                err=m*(h+2)*B
                todo=pend[:,js]
                out[:,js]=np.where(todo&(np.abs(val)>err),np.sign(val),out[:,js])
                pend[:,js]=todo&(np.abs(val)<=err)
                rem[:,js]=np.where(pend[:,js],val,0.0)
                if not pend.any(): return out
            for i,j in zip(*np.nonzero(pend)):
                stat[2]+=1
                a,p=self.pts[j]
                g=ys[i]
                v=(g>>(k*W))&mask
                for l in range(1,k+1):
                    v=(((g>>((k-l)*W))&mask)<<(p*l))-a*v
                out[i,j]=(v>0)-(v<0)
            return out

    def choices():
        for Q in (32,64,128):
            mesh=[(0,0)]
            for e in range(-r-6,18):
                q=max(4,Q//4) if e< -16 else Q
                p=q.bit_length()-1+max(0,-e)
                for a in range(q,2*q):
                    h=a<<max(0,e)
                    z=min(p,(h&-h).bit_length()-1)
                    mesh.append((h>>z,p-z))
            signs=Signs(mesh)(S)
            gaps=[]
            for row in signs:
                lastsign=1
                prev=0
                boxes=[]
                for j,sgn in enumerate(row):
                    if sgn==0: continue
                    if sgn!=lastsign:
                        boxes.append((prev,j))
                        lastsign=sgn
                    prev=j
                if len(boxes)!=k: break
                gaps.append(boxes)
            else:
                selected=[]
                for j in range(k-1):
                    lo=max(x[j][1] for x in gaps)
                    hi=min(x[j+1][0] for x in gaps)
                    if lo>hi: break
                    inds=list(dict.fromkeys(round(lo+(hi-lo)*f) for f in
                                            (.5,.3,.7,.15,.85,.05,.95)))
                    selected.append([mesh[i] for i in inds])
                if len(selected)==k-1: return selected
        return None

    groups=choices()
    if not groups:
        print("inconclusive separator proposal",r,flush=True)
        return
    pts=[p for group in groups for p in group]
    target=np.array([(-1)**j for j,group in enumerate(groups,1) for _ in group])
    engine=Signs(pts)
    alive=np.ones(len(pts),dtype=bool)
    ids=np.cumsum([0]+list(map(len,groups)))
    batch=[]

    def flush():
        if not batch: return True
        deadline()
        result=engine(batch)
        alive[:] &= np.all(result==target,axis=0)
        stat[1]+=len(batch)
        batch.clear()
        return all(alive[a:b].any() for a,b in zip(ids,ids[1:]))

    def visit(A,N,v,i,e,cap):
        if i==L:
            stat[0]+=1
            batch.extend(last(N,v,t) for t in range(2,cap+1))
            return len(batch)<384 or flush()
        for d in range(1,5-e):
            ne=e+d-1
            nc=nextcap(cap,d,ne)
            if nc<L-i+1: continue
            a,n=step(A,N,v,d,nc)
            if not visit(a,n,v+d,i+1,ne,nc): return False
        return True

    if not visit([0]*121,[1]+[0]*120,0,0,0,120) or not flush():
        print("auxiliary separator missed",r,stat,
              [j+1 for j,(a,b) in enumerate(zip(ids,ids[1:])) if not alive[a:b].any()],
              flush=True)
        return

    @cache
    def count(i,e,cap):
        if i==L: return (1,cap-1)
        out=[]
        for d in range(1,5-e):
            ne=e+d-1
            nc=nextcap(cap,d,ne)
            if nc>=L-i+1: out.append(count(i+1,ne,nc))
        return tuple(map(sum,zip(*out))) if out else (0,0)
    assert count(0,0,120)==tuple(stat[:2])
    seps=[pts[a+int(alive[a:b].argmax())] for a,b in zip(ids,ids[1:])]
    print("CERTIFIED all allowed packings",r,"prefixes, weights, exact fallback",stat,
          "separator list SHA256",sha256(repr(seps).encode()).hexdigest()[:20],
          "elapsed",round(monotonic()-start,1),flush=True)

run(5,True)
try:
    for r in range(49,116):
        if r not in (80,96):
            run(r)
except TimeoutError:
    print("budget reached; only fully certified ranks count",flush=True)
```
