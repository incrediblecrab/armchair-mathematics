```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# Both remaining dependent cores have four independent linear forms
# nonvanishing on their signed-sum holes. Normalize each scalar labeling
# to total 1. Then EVERY transverse-zero nine-subset must avoid scalar
# sum 2. Test how close each such labeling is to an affine function of Y.
# Four distances <=2 leave >=10 singleton indices on one affine 3-flat.
p3=3**np.arange(3)
Y=np.arange(27)[:,None]//p3%3
p4=3**np.arange(4)
Q=np.arange(81)[:,None]//p4%3
for h in [(13,26,31,37,39,40,62,74,78,80),(36,72)]:
    forms=Q[np.all(Q@Q[list(h)].T%3!=0,axis=1)]
    span={0}; basis=[]
    for a in forms:
        if int(a@p4) not in span:
            basis.append(int(a@p4))
            span={int(((Q[x]+i*a)%3)@p4) for x in span for i in range(3)}
    assert len(basis)==4
    print("holes, independent nonvanishing forms:",h,basis)

# Independent cap upper bound by exhaustive search fixing an affine frame.
# A cap of size ten would span F3^3 (a plane has only nine points).
third=((-Y[:,None]-Y[None,:])%3)@p3
frame=(0,1,3,9)
def extend(fixed,pool):
    count=Counter({len(fixed):1})
    while pool:
        a=min(pool); pool.remove(a)
        count+=extend(fixed+(a,),pool-set(map(int,third[a,list(fixed)])))
    return count
pool=set(range(27))-set(frame)-{int(third[a,b]) for a,b in combinations(frame,2)}
size=extend(frame,pool)
assert max(size)==9
print("caps containing the fixed 3-frame by size:",sorted(size.items()),flush=True)

# Rebuild all 50 profiles still open for core 134, plus the 8 explicitly
# printed examples for core 1. Normalize the transverse support by a frame.
order=np.array(list(frame)+[x for x in range(27) if x not in frame])
lab=np.argsort(order)
mats=Y[np.array(list(product(range(1,27),repeat=3)))]
lin=((Y[None,:,:]@mats)%3)@p3
lin=lin[np.all(np.sort(lin,axis=1)==np.arange(27),axis=1)]
add=((Y[:,None]+Y[None,:])%3)@p3
aff=np.concatenate([lab[add[t,lin[:,order]]].astype(np.uint8) for t in range(27)])
bits=1<<np.arange(27,dtype=np.uint32)
pre=np.bitwise_or.reduce(bits[np.argsort(aff,axis=1)[:,:4]],axis=1)
seen=set(); profiles=[]
for k in (17,18):
    for tail in combinations(range(4,27),k-4):
        ix=np.array((0,1,2,3)+tail)
        mask=int(bits[ix].sum())
        if mask in seen: continue
        can=np.flatnonzero((pre&mask)==pre)
        im=aff[can][:,ix]
        scores=np.bitwise_or.reduce(bits[im],axis=1)
        seen.update(map(int,np.unique(scores)))
        pts=order[ix].tolist()
        s=Y[pts].sum(axis=0)%3
        if k==18 and not s.any(): profiles.append(tuple(pts))
        if k==17:
            x=int((-s%3)@p3)
            if x in pts: profiles.append(tuple(pts+[x]))
assert len(profiles)==50
examples=[
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,13,14),(1,)*14+(4,)),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,13,14),(1,)*12+(2,2,2)),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,13,14),(1,)*9+(4,)+(1,)*5),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,13,14),(1,)*9+(2,2,2)+(1,)*3),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,13,14),(1,)*4+(2,1,1,2)+(1,)*4+(2,1,1)),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,15),(1,)*10+(2,2,2,2)),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,15),(1,1,1,2,1,1,2,1,1,1,1,1,1,4)),
 ((0,1,3,9,2,4,5,6,7,8,10,11,12,15),(1,1,1,2,1,1,2,1,1,1,1,4,1,1))]
for pts,ms in examples:
    profiles.append(tuple(pts)+tuple(x for x,m in zip(pts,ms) for _ in range(m-1)))

# Fix four affinely independent labels to zero. Pick index 17 by the
# total constraint. Complementation means it suffices to check nine-sets
# omitting that index. The other 13 indices are split as 5+8. For each
# of the 243 left labelings intersect exact bitsets of right labelings.
def integers(n):
    return (np.arange(3**n)[:,None]//(3**np.arange(n))%3).astype(np.int8)
def binary(n):
    return (np.arange(2**n)[:,None]//(2**np.arange(n))%2).astype(np.int8)
R=integers(8); L=integers(5)
rv=(binary(8)@R.T)%3
ok=[[int.from_bytes(np.packbits(row!=b,bitorder="little").tobytes(),"little")
     for b in range(3)] for row in rv]
lv=((2-binary(5)@L.T)%3).T
ix=np.array(list(combinations(range(17),9)))
codes=(1<<ix).sum(axis=1)>>4
all_r=(1<<len(R))-1
def scalar(points):
    y=Y[list(points)]
    assert len(points)==18 and not np.any(y.sum(axis=0)%3)
    assert tuple(points[:4])==frame
    masks=np.unique(codes[np.all(y[ix].sum(axis=1)%3==0,axis=1)])
    # Short right restrictions and multiple constraints on the same right
    # subset tend to empty the bitset earliest; order does not affect it.
    masks=sorted(map(int,masks),key=lambda m:((m>>5).bit_count(),m>>5,m&31))
    left=np.array([m&31 for m in masks])
    right=[ok[m>>5] for m in masks]
    rows=[]
    for i,ls in enumerate(lv[:,left].tolist()):
        bs=all_r
        for b,choices in zip(ls,right):
            bs &= choices[b]
            if not bs: break
        while bs:
            bit=bs&-bs; bs-=bit
            t=np.r_[np.zeros(4,dtype=np.int8),L[i],R[bit.bit_length()-1]]
            rows.append(np.r_[t,(1-int(t.sum()))%3])
    rows=np.array(rows,dtype=np.int8)
    affvals=(Q[:,0,None]+Q[:,1:]@y.T)%3
    dist=np.count_nonzero(rows[:,None]!=affvals,axis=2).min(axis=1)
    return dict(sorted(Counter(map(int,dist)).items()))

stats=Counter(); maxdist=Counter()
for i,pts in enumerate(profiles):
    hist=scalar(pts)
    stats[max(hist),sum(hist.values())]+=1
    maxdist[i<50,max(hist)]+=1
    if i>=50 or i<4: print("profile",i,"valid scalar labelings by affine distance:",hist,flush=True)
print("profile counts (in complete 50-profile class, maximum affine distance):",sorted(maxdist.items()))
print("maximum distance / total valid scalar labelings / profile count:",sorted(stats.items()))
```
