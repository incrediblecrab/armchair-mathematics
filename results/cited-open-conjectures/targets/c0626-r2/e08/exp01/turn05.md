```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Residual affine rank 4. Seek a fixed two-dimensional residual direction W
# such that EVERY plane projection injective on W has the full ten-sum layer.
# Such an anchor yields a pairing without searching the ten full sites:
# if full affine span F has rank >=5 modulo W, the endpoint lemma in V/W
# gives five disjoint full pairs independent modulo W.
def normalized_images(rows, d=0):
    if len(rows)==4:
        if d==2:
            yield rows
        return
    if d==0: choices=[((0,0),0),((1,0),1)]
    elif d==1: choices=[((i,0),1) for i in range(5)]+[((0,1),2)]
    else: choices=[(v,2) for v in product(range(5),repeat=2)]
    for v,e in choices:
        yield from normalized_images(rows+(v,),e)
M=np.array(list(normalized_images(())),dtype=np.int16)  # 806 maps H -> plane
assert M.shape==(806,4,2)
pl=np.array([M[:,i,0]*M[:,j,1]-M[:,i,1]*M[:,j,0]
             for i,j in combinations(range(4),2)],dtype=np.int16).T%5
# W_j = image of M_j as 4x2 matrix. Injectivity under projection i = nonzero determinant.
inj=(pl@pl.T)%5!=0
assert np.all(inj.sum(axis=0)==625)
forms=np.array([v for v in product(range(5),repeat=4)
                if any(v) and next(t for t in v if t)==1],dtype=np.int16)
inside=np.all((forms@M)%5==0,axis=2).T # hyperplane x W
assert inside.shape==(156,806)
ann=(forms@forms.T)%5==0   # hyperplane x projective point
bits=np.left_shift(np.uint32(1),np.arange(25,dtype=np.uint32))
I=np.eye(4,dtype=np.int16)
def norm(v):
    u=pow(next(int(x) for x in v if x),-1,5)
    return tuple(int(x)*u%5 for x in v)
rels={norm(v+((-sum(v))%5,)) for v in product(range(5),repeat=5)
      if sum(t!=0 for t in v+((-sum(v))%5,))>=3}
profiles=[c for c in combinations_with_replacement(range(1,5),6) if sum(c)==18]
for caps in profiles:
    reorder=[p for p in permutations(range(6)) if tuple(caps[i] for i in p)==caps]
    C=np.array([v for v in product(*(range(c+1) for c in caps)) if sum(v)==10],
               dtype=np.int16)
    todo=set(rels)
    H=Counter(); traps=Counter(); witness=None
    while todo:
        L=min(todo)
        orb={norm(tuple(L[i] for i in p)) for p in reorder}
        assert orb<=todo
        todo-=orb
        if any(sum(v)==5 and all(x<=c for x,c in zip(v,caps))
               for v in (tuple(k*x%5 for x in L) for k in range(1,5))):
            continue
        j=next(i for i in range(1,6) if L[i])
        R=np.zeros((6,4),dtype=np.int16)
        R[[i for i in range(1,6) if i!=j]]=I
        R[j]=(-np.array(L)@R*pow(L[j],-1,5))%5
        assert not (np.array(L)@R%5).any()
        S=(C@R)%5
        S=np.unique(S,axis=0)
        bad=[]
        for start in range(0,len(M),96):
            Q=(S@M[start:start+96])%5
            masks=np.bitwise_or.reduce(bits[5*Q[:,:,0]+Q[:,:,1]],axis=1)
            bad.extend((masks!=(1<<25)-1).tolist())
        anchors=~inj[bad].any(axis=0)
        na=int(anchors.sum())
        # For rank-six F not containing H, W outside F suffices. Identify
        # all exceptional choices of the relative hyperplane A=F intersect H.
        ntrap=int(inside[:,anchors].all(axis=1).sum())
        # If H <= F of rank six, only need a full scalar ten-sum layer.
        # An anchor point not killed by the five-pair quotient makes this work.
        vals=(S@forms.T)%5
        scalar_bad=np.bitwise_or.reduce(bits[vals],axis=0)!=31
        npoint=int(ann[scalar_bad].all(axis=0).sum())
        H[na>0,npoint>0]+=len(orb)
        traps[ntrap]+=len(orb)
        if witness is None or (ntrap,-na) > witness[:2]:
            witness=(ntrap,-na,L,int(np.sum(bad)),npoint)
    print("caps",caps,"N5-free labeled relations by (plane anchor exists,scalar anchor exists)",
          sorted(H.items()),"rank-six #exceptional relative hyperplanes -> relations",
          sorted(traps.items()),"worst (#traps,-#anchors,L,#bad projections,#scalar anchors)",
          witness,flush=True)
```
