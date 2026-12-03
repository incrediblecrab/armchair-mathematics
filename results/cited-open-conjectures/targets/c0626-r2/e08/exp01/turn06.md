```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Full affine rank six: translate a full site to zero, let F be the
# full-site hyperplane, and first require the residual ten-sum to lie in F.
# On that slice a single anchor direction suffices, not a whole plane.
# Compute this criterion for EVERY labeled N5-free residual support of
# ranks 3,4,5 and every relative hyperplane, including H contained in F.
def projective(r):
    return np.array([v for v in product(range(5), repeat=r)
                     if any(v) and next(x for x in v if x)==1], dtype=np.int16)

forms = {r:projective(r) for r in (3,4,5)}
w = 5**np.arange(5, dtype=np.int16)
glob = forms[5]
idx = np.full(3125,-1,dtype=np.int16)
for a in range(1,5):
    idx[((a*glob)%5)@w] = np.arange(len(glob),dtype=np.int16)
eye = np.eye(5,dtype=np.int16)
def images(rows,d,r):
    if len(rows)==6:
        if d==r and len(set(rows))==6:
            yield rows
        return
    if len(rows)+r-d>6:
        return
    for v in product(range(5),repeat=d):
        p=v+(0,)*(r-d)
        if p not in rows:
            yield from images(rows+(p,),d,r)
    if d<r:
        yield from images(rows+(tuple(eye[d,:r].tolist()),),d+1,r)

supports={}
orth={}
for r,Q in forms.items():
    P=np.array(list(images(((0,)*r,),0,r)),dtype=np.int16)
    raw=((P[:,1:,:]@Q.T)%5).transpose(0,2,1)@w
    I=idx[raw]
    assert (I>=0).all()
    supports[r]=(P,I)
    A=(Q@Q.T)%5==0
    orth[r]=[int.from_bytes(b.tobytes(),'little') for b in np.packbits(A,axis=1,bitorder='little')]
print("Labeled distinct residual supports up to affine maps:",
      {r:len(p) for r,(p,i) in supports.items()},flush=True)

profiles=[c for c in combinations_with_replacement(range(1,5),6) if sum(c)==18]
bits=np.array([1,2,4,8,16],dtype=np.uint8)
for caps in profiles:
    C={n:np.array([a for a in product(*(range(v+1) for v in caps)) if sum(a)==n],
                  dtype=np.int16) for n in (5,10)}
    Y=bits[(C[10][:,1:]@glob.T)%5]
    # B[l,m] means the scalar m-layer on the l=0 slice misses a value.
    B=np.empty((782,781),dtype=bool)
    B[-1]=np.bitwise_or.reduce(Y,axis=0)!=31
    for l in range(781):
        B[l]=np.bitwise_or.reduce(Y[Y[:,l]==1],axis=0,initial=np.uint8(0))!=31
    for r,(P,indices) in supports.items():
        valid=np.ones(len(P),dtype=bool)
        for start in range(0,len(P),128):
            valid[start:start+128]=~(((C[5]@P[start:start+128])%5==0).all(axis=2)).any(axis=1)
        n=len(forms[r]); masks=orth[r]; ALL=(1<<n)-1
        hist=Counter(); failures=Counter(); example=None
        for j in np.flatnonzero(valid):
            I=indices[j]
            rows=np.concatenate((I,[-1]))
            bad=B[rows[:,None],I]
            packed=np.packbits(bad,axis=1,bitorder='little')
            failed=[]
            for l,row in enumerate(packed):
                active=int.from_bytes(row.tobytes(),'little')
                anchor=ALL if l==n else masks[l]
                while active and anchor:
                    t=active & -active
                    anchor &= masks[t.bit_length()-1]
                    active ^= t
                if not anchor:
                    failed.append(l)
            proper=sum(l!=n for l in failed)
            hist[proper,n in failed]+=1
            if failed:
                failures["proper"]+=proper
                failures["contained"]+=int(n in failed)
                if example is None:
                    l=failed[0]
                    example=(P[j].tolist(),forms[r][l].tolist() if l<n else [0]*r)
        print("caps",caps,"residual rank",r,"N5-free supports",int(valid.sum()),
              "all cuts certified",hist[0,False],
              "proper/contained uncertified cuts",dict(failures),
              "worst number of proper failures per support",max((k[0] for k in hist),default=0),
              "first uncertified (sites,cut)",example,flush=True)
```
