```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import base64, json, zlib
from collections import defaultdict
from itertools import product
from math import lcm
from fractions import Fraction as F
import numpy as np
from scipy.sparse import coo_matrix, diags

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=np.int64)

def split_faces(B,den):
    m = B.shape[1]
    ix = np.arange(1<<(4+m))
    S = 1-2*((ix[:,None]>>np.arange(4+m))&1)
    d = den-((S[:,:4]@B)*S[:,4:]).sum(axis=1)
    assert d.min()==0
    ii=[];jj=[];vv=[]
    # Fixed denominator avoids the incidental lcm overflow in turn 7.
    L=840
    for i,j in zip(*np.nonzero(B)):
        a,b = 1<<int(i),1<<(4+int(j))
        v = ix[(ix&(a|b))==0]
        x,y = np.stack((v,v^a)),np.stack((v^a^b,v^b))
        gap=d[x]+d[y]
        order=(gap>0).astype(int)+(d[x]*d[y]>0)
        pref=gap*(order==order.max(axis=0))
        assert np.all(pref.sum(axis=0)>0)
        u=(2*L*pref[0]+pref.sum(axis=0))//(2*pref.sum(axis=0))
        wt=2*B[i,j]*np.stack((u,L-u))
        assert np.all(wt.sum(axis=0)==2*L*B[i,j])
        ii.extend((x.ravel(),y.ravel()))
        jj.extend((y.ravel(),x.ravel()))
        vv.extend((wt.ravel(),wt.ravel()))
    K=coo_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),
                 shape=(len(d),len(d))).tocsr()
    K.eliminate_zeros()
    return d,K,L

def face_pairs(base,mask):
    q=mask
    while q:
        if q>mask^q:
            yield base^q,base^(mask^q)
        q=(q-1)&mask

for rid,(den,w) in enumerate(reps):
    if rid<15: continue
    ids=np.flatnonzero(w)
    B=R[ids].T*np.array(w,dtype=np.int64)[ids]
    d,K,L=split_faces(B,den)
    T=np.flatnonzero(d==0); Z=np.flatnonzero(d)
    assert K[T][:,T].nnz==0
    H=K[T][:,Z]
    LL=K[Z][:,Z]
    alpha=max(F(int(n),int(L*g)) for n,g in
              zip(np.asarray(abs(LL).sum(1)).ravel(),d[Z]))
    h=lcm(*map(int,set(d[Z])))
    assert int(abs(H).sum(1).max())*int(abs(H).sum(0).max())*h < 2**63
    C=(H@diags(h//d[Z],dtype=np.int64)@H.T).toarray()
    scale=L*L*h
    assert np.array_equal(C,C.T)
    # Product-state amplitudes obey p_x p_y = p_u p_v for every pair
    # of opposite corners of the same coordinate face. Transfer the
    # tight-tight part of the second-order Schur bound accordingly.
    groups=defaultdict(int)
    for i,j in zip(*np.nonzero(np.triu(C,1))):
        x,y=int(T[i]),int(T[j])
        groups[x&y,x^y]+=int(C[i,j])
    C0=np.diag(np.diag(C)).astype(float)
    lookup={int(x):j for j,x in enumerate(T)}
    # Build a symmetric matrix N with <N>_product=<C>_product.
    # All entries in N are kept exact; C0 is just for a spectral diagnostic.
    Nr=[{} for _ in d]
    for i,x in enumerate(T):
        Nr[x][int(x)]=F(int(C[i,i]),scale)
    full=other=0
    for (base,mask),total in groups.items():
        if not total: continue
        pairs=list(face_pairs(base,mask))
        assert len(pairs)*2==2**mask.bit_count()
        cat=[int(bool(d[x]))+int(bool(d[y])) for x,y in pairs]
        typ=max(cat)
        take=[(x,y) for (x,y),c in zip(pairs,cat) if c==typ]
        val=F(total,scale*len(take))
        if typ: other+=1
        else: full+=1
        for x,y in take:
            Nr[x][y]=Nr[y][x]=val
            if typ==0:
                i,j=lookup[x],lookup[y]
                C0[i,j]=C0[j,i]=float(val*scale)
    tight_bound=max(sum(abs(v) for y,v in Nr[x].items() if not d[y]) for x in T)
    loose_bound=max(sum(abs(v) for y,v in Nr[x].items() if d[y])/int(d[x])
                    for x in Z)
    top=max(sum(abs(v) for y,v in Nr[x].items() if d[y]) for x in T)
    bot=max(sum(abs(v) for y,v in Nr[x].items() if not d[y])/int(d[x])
            for x in Z)
    # Reserve delta*D from the first square completion, so that
    # E <= den-delta<D> + t^2 <N>/(1-alpha*t-delta).
    # If N_TT <= a I, N_LL <= b D, and ||N_TL D^-1/2||² <= c,
    # its residual Schur bound costs t^2*c/(delta*k-t^2*b)
    # in the coefficient numerator, with k=1-alpha*t-delta.
    t=F(1,128)
    best=None
    for j in range(1,120):
        delta=F(j,1000)
        k=1-alpha*t-delta
        rem=delta*k-t*t*loose_bound
        if rem>0 and k>0:
            ub=(tight_bound+t*t*top*bot/rem)/(k*den)
            if best is None or ub<best[0]: best=ub,delta
    ev=np.linalg.eigvalsh(C0/(scale*den))[-1]
    print("id",rid,"full/movable faces",full,other,
          "TT diagonal",float(np.diag(C0).max()/(scale*den)),
          "TT spectral %.8f"%ev,"exact TT row/beta",str(tight_bound/den),
          "uniform coefficient",None if best is None else round(float(best[0]),8),
          "certified",best is not None and best[0]<=F(499,1000),
          "delta",None if best is None else str(best[1]),flush=True)
```

