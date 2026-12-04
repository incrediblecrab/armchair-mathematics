```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import base64, json, zlib
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix, diags

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=np.int64)

# Product of real two-component spinors: expectations of Z and X are
# precisely the longitudinal and transverse coordinates on the unit circle.
# For each two-bit face, the two opposite-corner products of amplitudes
# are identical. Its XX coefficient may therefore be divided arbitrarily
# between the two diagonals, including differently on different faces.
# Seek a PSD upper certificate at all small tilts using this freedom.
from fractions import Fraction as F
from math import lcm

for rid,(den,ww) in enumerate(reps):
    if rid<15:
        continue
    I=np.flatnonzero(ww)
    B=R[I].T*np.array(ww)[I]
    m=len(I)
    bits=4+m
    idx=np.arange(1<<bits)
    signs=1-2*((idx[:,None]>>np.arange(bits))&1)
    d=den-((signs[:,:4]@B)*signs[:,4:]).sum(1)
    assert d.min()==0
    tight=np.flatnonzero(d==0)
    loose=np.flatnonzero(d>0)
    rr=[]; cc=[]; nums=[]; ds=[]
    frac_cache={}
    for i,j in zip(*np.nonzero(B)):
        a,b=1<<int(i),1<<(4+int(j))
        for v in idx[(idx&(a|b))==0].tolist():
            pairs=((v,v^a^b),(v^a,v^b))
            gaps=[(int(d[x]),int(d[y])) for x,y in pairs]
            # Avoid tight-tight edges. Prefer loose-loose edges. If both
            # options are tight-loose, split in proportion to the loose gap.
            pref=[(2 if x*y else int(x+y>0), x+y) for x,y in gaps]
            order=max(p[0] for p in pref)
            assert order>0
            wt=[(x if o==order else 0) for o,x in pref]
            for (x,y),w in zip(pairs,wt):
                if not w:
                    continue
                key=(2*int(B[i,j])*w,sum(wt))
                if key not in frac_cache:
                    frac_cache[key]=F(*key)
                f=frac_cache[key]
                rr.extend([x,y]); cc.extend([y,x])
                nums.extend([f.numerator]*2); ds.extend([f.denominator]*2)
    L=lcm(*set(ds))
    assert L*abs(B).sum()*2<2**31
    mat=coo_matrix((np.array(nums,dtype=np.int64)*(L//np.array(ds)),
                    (rr,cc)),shape=(len(idx),len(idx))).tocsr()
    assert mat[tight][:,tight].nnz==0
    TL=mat[tight][:,loose]
    LL=mat[loose][:,loose]
    # alpha is a rigorous row-sum bound for D^(-1/2) LL D^(-1/2),
    # by similarity with D^(-1) LL. Hence D-t LL >= (1-t alpha)D.
    row_sum=np.asarray(abs(LL).sum(1)).ravel()
    alpha=max(F(int(n),int(L*g)) for n,g in zip(row_sum,d[loose]))
    K=lcm(*map(int,set(d[loose].tolist())))
    bound=(int(abs(TL).sum(axis=1).max())*
           int(abs(TL).sum(axis=0).max())*K)
    assert bound<2**63
    C=(TL@diags(K//d[loose],dtype=np.int64)@TL.T).toarray()
    scale=K*L**2
    gersh=F(int(abs(C).sum(1).max()),scale*den)
    ev=np.linalg.eigvalsh(C.astype(float)/(scale*den))[-1]
    diag=F(int(np.diag(C).max()),scale*den)
    ok=alpha<128 and gersh < F(499,1000)*(1-alpha/128)
    print("id",rid,"tight states",len(tight),"loose mixing",str(alpha),
          "leading coefficient / beta: diagonal",str(diag),
          "spectral %.8f"%ev,"exact row bound",str(gersh),
          "certified through t=1/128",ok,flush=True)
```
