```python
from pathlib import Path
import sys
work = Path("/tmp/heavy12_kp0nahj4")
sys.path.insert(0,str(work))
src = r'''
from catalog import *
from functools import lru_cache

D=layouts()
a,b,c,N,d,e,key=D
typ=((N>>d)&1)+((N>>e)&1)
nlay=len(a)
pc=np.array([i.bit_count() for i in range(1<<14)],dtype=np.int16)
J=np.arange(7)
U=np.arange(128,dtype=np.int16)
inc=((U[:,None]>>J)&1).astype(np.int16)

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def unpack(n):
    return np.unpackbits(np.frombuffer(n.to_bytes((nlay+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:nlay]

def demands():
    x=3-3*(a[:,None]==J)-(b[:,None]==J)-(c[:,None]==J)
    y=3-((N[:,None]>>J)&1)-(d[:,None]==J)-(e[:,None]==J)
    return [(v.astype(np.int16)@inc.T,idx.reshape(-1)) for v,idx in
            (np.unique(m,axis=0,return_inverse=True) for m in (x,y))]
dem=demands()

# All ordered diagonal-free cut rectangles on one seven-vertex class
# with at most two vertices outside its two sides.
pairs=[(l,r) for l in range(128) for r in range(128)
       if not l&r and (127^l^r).bit_count()<=2]
ix=np.full((128,128),-1,dtype=np.int16)
for j,(l,r) in enumerate(pairs): ix[l,r]=j
pl,pr=np.array(pairs,dtype=np.int16).T
base=pc[U,None]-inc
sm=U[None,:] & (127^pl[:,None])
small=pc[sm][:,:,None]-inc[sm]
available=np.where(inc[pr][:,None,:]!=0,small,base[None,:,:])
del small
@lru_cache(maxsize=2)
def hall(side,cols):
    # Source->row capacities = demands; row->col = 1 exactly when allowed;
    # col->sink capacities = cols. Minimize over col sets for each row set I.
    cap=np.minimum(available,np.array(cols,dtype=np.int16)).sum(axis=2,dtype=np.int16)
    need,idx=dem[side]
    ok=np.empty((len(pl),len(need)),bool)
    for j in range(0,len(pl),32):
        ok[j:j+32]=(need[None,:,:]<=cap[j:j+32,None,:]).all(axis=2)
    unique,inv=np.unique(ok,axis=0,return_inverse=True)
    bs=[bits(v[idx]) for v in unique]
    return [bs[i] for i in inv.reshape(-1)]

def partitions():
    LL=[]; RR=[]
    for i,j in combinations(range(14),2):
        rem=16383^(1<<i)^(1<<j)
        l=(rem-1)&rem
        while l:
            LL.append(l); RR.append(rem^l)
            l=(l-1)&rem
    return np.array(LL,np.uint16),np.array(RR,np.uint16)
LL,RR=partitions()
assert len(LL)==91*4094

ALL=(1<<nlay)-1
lm=[[bits(((l>>v)&1)!=0) for l in range(128)] for v in (a,b,c)]
rm=[[bits((r&N)!=0) for r in range(128)],
    [bits(((r>>d)&1)!=0) for r in range(128)],
    [bits(((r>>e)&1)!=0) for r in range(128)]]
@lru_cache(maxsize=256)
def interface_ok(l,r):
    return ALL^(lm[0][l]&rm[0][r] | lm[1][l]&rm[1][r] | lm[2][l]&rm[2][r])

def cut_arrays(H,E,intervals):
    cr=np.zeros(len(LL),np.uint16)
    for j,(y,x) in enumerate(E):
        cr |= (((LL>>y)&(RR>>x)&1)<<j)
    single=(cr!=0)&((cr&(cr-1))==0)
    L,R,cr=LL[single],RR[single],cr[single]
    result=[]
    for j,(lo,hi) in enumerate(intervals):
        ok=(cr==1<<j)&(pc[R]>=lo)&(pc[R]<=hi)
        result.append((L[ok],R[ok]))
    return result

def support(H,E,intervals):
    xok=hall(0,tuple(4-H.degree(j) for j in range(7)))
    yok=hall(1,tuple(4-H.degree(j) for j in range(7,14)))
    out=np.zeros(nlay,np.uint16)
    cutcounts=[]
    for j,(L,R) in enumerate(cut_arrays(H,E,intervals)):
        xl,xr,yl,yr=L&127,R&127,L>>7,R>>7
        sig=0
        count=0
        for xx,yy,l,r in zip(ix[xl,xr].tolist(),ix[yr,yl].tolist(),xl.tolist(),yr.tolist()):
            assert xx>=0 and yy>=0
            if xok[xx] and yok[yy]:
                k=xok[xx]&yok[yy]&interface_ok(l,r)
                if k:
                    sig |= k
                    count+=1
        out|=unpack(sig).astype(np.uint16)<<j
        cutcounts.append((len(L),count))
    return out,cutcounts
'''
(work/"cutlib.py").write_text(src)
from cutlib import *
import hashlib,time
t0=time.monotonic()
sha=hashlib.sha256()
hist=Counter()
for i,(p,ki,kj,H,E,intervals,reason) in enumerate(forests()):
    if reason!="eligible": continue
    ids=np.load(work/f"orb{i}.npz")["ids"]
    out,cc=support(H,E,intervals)
    score=pc[out[ids]]
    np.savez_compressed(work/f"support{i}.npz",out=out)
    sha.update(out.astype("<u2").tobytes())
    for z in range(3):
        hist.update({(p,z,h):int(n) for h,n in enumerate(np.bincount(score[typ[ids]==z],minlength=13))})
    print(i,"cut counts before/after single-cut flow",np.sum(cc,axis=0).tolist(),
          "max",int(score.max()),"all 12 by overlap",np.bincount(typ[ids[score==12]],minlength=3).tolist(),
          "seconds",round(time.monotonic()-t0,1),flush=True)
print("individually supported arcs histogram, bins 0..12")
for p in (8,7):
    for z in range(3):
        print(p,z,[hist[p,z,h] for h in range(13)])
print("support signature digest",sha.hexdigest())
```
