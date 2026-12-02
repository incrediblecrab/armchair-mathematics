```python
from functools import cache
from hashlib import sha256
from math import comb, factorial
from time import monotonic
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

start = monotonic()

def certify(r):
    L, k = r-1, (r-1)//2
    m = k+1
    nw = (factorial(L+3).bit_length()+120+64)//64
    W = 64*nw
    mask = (1<<W)-1
    counts = [0,0,0]

    @cache
    def coeff(v,d):
        return [(comb(v+d+j,v),comb(j+d-1,d-1)) for j in range(121-v-d)]

    def step(A,N,v,d,cap):
        u=N[0]
        aa,nn=[],[]
        for (c,h),x,y in zip(coeff(v,d)[:cap+1],A[d:],N[d:]):
            a=h*(c*u-y)
            aa.append(a)
            nn.append(a+((h*x)<<W))
        return aa,nn

    @cache
    def ends(v):
        return tuple(comb(v+t,v) for t in range(121-v))

    def leaf(N,v,t):
        return ends(v)[t]*N[0]-N[t]

    def capnext(cap,d,e):
        return min(cap-d,8 if e==3 else 40 if e==2 else 120)

    # Ignoring bottom loops deletes whole singleton primal classes (coloops).
    # Thus the effective number of labeled elements is a sum of at most 15
    # allowed sizes. This saves work near the upper end of the grid.
    possible={0}
    for _ in range(15):
        possible={u+d for u in possible for d in (0,1,2,4,8)}

    @cache
    def ts(v,cap):
        return tuple(t for t in range(2,cap+1) if v+t in possible)

    def sample(pos):
        A,N=[0]*121,[1]+[0]*120
        v=e=0
        cap=120
        for i in range(L):
            d=1+pos.count(i)
            e+=d-1
            cap=capnext(cap,d,e)
            if cap<L-i+1: return ()
            A,N=step(A,N,v,d,cap)
            v+=d
        tt=ts(v,cap)
        return tuple(leaf(N,v,t) for t in sorted({tt[0],tt[-1]})) if tt else ()

    samples=[(),(0,),(L-1,),(0,L-1),(0,0),(L-1,L-1),(L-1,)*3]
    for i in (0,L//4,L//2,L-1):
        for j,h in ((L-37,L-6),(L-25,L-7),(L-12,L-3),
                    (L-5,L-5),(L-1,L-1),(L-19,L-5)):
            samples.append(tuple(sorted((i,j,h))))
    S=list(dict.fromkeys(y for p in samples for y in sample(p)))
    ref=S[0]
    cols=[((ref>>(i*W))&mask).bit_length() for i in range(m)]
    col=np.array(cols,dtype=np.int32)
    assert min(cols)>0
    bits,depth=21,5
    B=1<<bits
    assert 2*depth*m*B*B<1<<53

    class Signs:
        def __init__(self,pts):
            self.pts=pts
            a=[[] for _ in range(depth)]
            for h,p in pts:
                ts=[h**i<<(p*(k-i)) for i in range(m)]
                ex=max(c+x.bit_length() for c,x in zip(cols,ts) if x)
                for j,out in enumerate(a,1):
                    ws=[]
                    for i,(x,c) in enumerate(zip(ts,cols)):
                        sh=ex-c-bits*j
                        w=((x>>sh) if sh>=0 else (x<<-sh))&(B-1)
                        ws.append(-w if i&1 else w)
                    out.append(ws)
            self.t=[np.asarray(z,dtype=np.float64).T.copy() for z in a]

        def __call__(self,ys):
            a=np.frombuffer(b"".join(y.to_bytes(8*nw*m,"little") for y in ys),
                            dtype="<u8").reshape(len(ys),m,nw)
            ix=nw-1-(a[:,:,::-1]!=0).argmax(axis=2)
            ri=np.arange(len(ys))[:,None]
            ci=np.arange(m)[None,:]
            high=a[ri,ci,ix]
            assert np.all(high[:,0]) and np.all(high[:,-1])
            ex=np.where(high!=0,64*ix+np.frexp(high.astype(np.float64))[1],-10000)
            raw=(ex-col).max(axis=1)[:,None]+col[None,:]
            mats=[]
            rem=np.zeros((len(ys),len(self.pts)),dtype=np.float64)
            out=np.zeros(rem.shape,dtype=np.int8)
            pend=np.ones(rem.shape,dtype=bool)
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
                # Binary64 represents each retained integer exactly; the
                # sum of omitted digit diagonals is strictly below err.
                err=m*(h+2)*B
                todo=pend[:,js]
                out[:,js]=np.where(todo&(np.abs(val)>err),np.sign(val),out[:,js])
                pend[:,js]=todo&(np.abs(val)<=err)
                rem[:,js]=np.where(pend[:,js],val,0.0)
                if not pend.any(): return out
            for i,j in zip(*np.nonzero(pend)):
                counts[2]+=1
                h,p=self.pts[j]
                y=ys[i]
                v=(y>>(k*W))&mask
                for l in range(1,k+1):
                    v=(((y>>((k-l)*W))&mask)<<(p*l))-h*v
                out[i,j]=(v>0)-(v<0)
            return out

    def canon(h,p):
        if not h: return (0,0)
        z=min(p,(h&-h).bit_length()-1)
        return h>>z,p-z

    def find_groups():
        for Q in (32,64):
            mesh=[(0,0)]
            for e in range(-r-6,16):
                q=max(4,Q//4) if e< -16 else Q
                p=q.bit_length()-1+max(0,-e)
                for h in range(q,2*q):
                    mesh.append(canon(h<<max(0,e),p))
            sig=Signs(mesh)(S)
            gaps=[]
            for row in sig:
                sg=1
                prev=0
                boxes=[]
                for j,val in enumerate(row):
                    if not val: continue
                    if val!=sg:
                        boxes.append((prev,j))
                        sg=val
                    prev=j
                if len(boxes)!=k: break
                gaps.append(boxes)
            else:
                ranges=[]
                fine=set()
                for j in range(k-1):
                    il=max(x[j][0] for x in gaps)
                    ih=min(x[j+1][1] for x in gaps)
                    if il>=ih: break
                    a,p=mesh[il]
                    b,q=mesh[ih]
                    w=max(p,q)
                    a,b=a<<(w-p),b<<(w-q)
                    grid=[canon(64*a+(b-a)*t,w+6) for t in range(65)]
                    ranges.append(grid)
                    fine.update(grid)
                if len(ranges)!=k-1: continue
                fine=sorted(fine)
                si=Signs(fine)(S)
                si={p:si[:,i] for i,p in enumerate(fine)}
                groups=[]
                for j,grid in enumerate(ranges,1):
                    good=[p for p in grid if np.all(si[p]==(-1)**j)]
                    if not good: break
                    ix=list(dict.fromkeys(round((len(good)-1)*t/16)
                                          for t in (8,4,12,1,15)))
                    groups.append([good[i] for i in ix])
                if len(groups)==k-1: return groups
        return None

    groups=find_groups()
    if not groups:
        print("proposal inconclusive",r,flush=True)
        return
    pts=[p for g in groups for p in g]
    offsets=np.cumsum([0]+list(map(len,groups)))
    signs=np.array([(-1)**j for j,g in enumerate(groups,1) for _ in g])
    alive=np.ones(len(pts),dtype=bool)
    engine=Signs(pts)
    batch=[]

    def flush():
        if not batch: return True
        if monotonic()-start>270: raise TimeoutError
        alive[:] &= np.all(engine(batch)==signs,axis=0)
        counts[1]+=len(batch)
        batch.clear()
        return all(alive[a:b].any() for a,b in zip(offsets,offsets[1:]))

    def visit(A,N,v,i,e,cap):
        if i==L:
            tt=ts(v,cap)
            counts[0]+=bool(tt)
            batch.extend(leaf(N,v,t) for t in tt)
            return len(batch)<512 or flush()
        for d in range(1,5-e):
            ne=e+d-1
            nc=capnext(cap,d,ne)
            if nc<L-i+1: continue
            a,n=step(A,N,v,d,nc)
            if not visit(a,n,v+d,i+1,ne,nc): return False
        return True

    if not visit([0]*121,[1]+[0]*120,0,0,0,120) or not flush():
        print("auxiliary gap missed",r,counts,
              [j+1 for j,(a,b) in enumerate(zip(offsets,offsets[1:]))
               if not alive[a:b].any()],flush=True)
        return

    @cache
    def count(i,e,cap):
        if i==L:
            tt=ts(i+e,cap)
            return int(bool(tt)),len(tt)
        a=b=0
        for d in range(1,5-e):
            ne=e+d-1
            nc=capnext(cap,d,ne)
            if nc>=L-i+1:
                x,y=count(i+1,ne,nc)
                a+=x;b+=y
        return a,b

    assert count(0,0,120)==tuple(counts[:2])
    seps=[pts[a+int(alive[a:b].argmax())] for a,b in zip(offsets,offsets[1:])]
    assert all(a*(1<<q)<b*(1<<p) for (a,p),(b,q) in zip(seps,seps[1:]))
    print("CERTIFIED",r,"prefixes, final-size profiles, Horner fallbacks",counts,
          "first and last dyadic separators",seps[0],seps[-1],
          "separator SHA256",sha256(repr(seps).encode()).hexdigest()[:20],
          "elapsed",round(monotonic()-start,1),flush=True)

try:
    for r in range(104,116):
        certify(r)
except TimeoutError:
    print("budget reached; only completed ranks count",flush=True)
```
