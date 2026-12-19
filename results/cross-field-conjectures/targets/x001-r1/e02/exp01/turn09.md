```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import base64, json, zlib
from itertools import permutations, product
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=np.int64)
S = np.array([(1,)+a for a in product((-1,1),repeat=3)],dtype=np.int64)
M = {}
for i,(d,w) in enumerate(reps):
    I=np.flatnonzero(w)
    M[i]=(d,R[I].T*np.array(w,dtype=np.int64)[I])

def canonical(B):
    cols=[]
    for v in B.T:
        first=next(x for x in v if x)
        cols.append(tuple(map(int,v if first>0 else -v)))
    return tuple(sorted(cols))

# Pull back a known bound by signed repetition of Bob settings; this
# includes both ordinary embeddings and merging several source columns.
orbits={}
for src in (2,3,4,5,6,7,8,9,10,11,12,13,14,16,18,21,24,26,15,25):
    d,B=M[src]
    orbits[src]=[np.array(b,dtype=np.int64).T for b in sorted({
        canonical(B[list(p)]*s[:,None]) for p in permutations(range(4)) for s in S
    })]

def get_atoms(rid,sources):
    d,B=M[rid]
    m=B.shape[1]
    T=np.array(list(product((-1,1),repeat=m)),dtype=np.int64)
    si,ti=np.where(S@B@T.T==d)
    ss,tt=S[si],T[ti]
    atoms={}
    for src in sources:
        den,_=M[src]
        for C in orbits[src]:
            Y=ss@C
            if (abs(Y).sum(axis=1)!=den).any():
                continue
            opts=[]
            for y in Y.T:
                ok=np.all(y[:,None]*tt>=0,axis=0)
                neg=np.all(y[:,None]*tt<=0,axis=0)
                a=[(int(j),1) for j in np.flatnonzero(ok)]
                a.extend((int(j),-1) for j in np.flatnonzero(neg))
                if not a:
                    break
                opts.append(a)
            if len(opts)!=C.shape[1]:
                continue
            for assign in product(*opts):
                D=np.zeros_like(B)
                for col,(j,sgn) in zip(C.T,assign):
                    D[:,j]+=sgn*col
                key=(den,tuple(map(int,D.ravel())))
                if key not in atoms:
                    atoms[key]=(src,canonical(C),assign)
    return atoms

def decompose(rid,sources):
    atoms=get_atoms(rid,sources)
    if not atoms: return None
    d,B=M[rid]
    keys=list(atoms)
    cols=np.array([v for den,v in keys],dtype=np.int64).T
    ds=np.array([den for den,v in keys])
    A=np.vstack([cols,ds])
    b=np.r_[B.ravel(),d]
    opt=linprog(np.zeros(len(ds)),A_eq=A,b_eq=b,bounds=(0,None),method="highs")
    if not opt.success:
        assert opt.status==2
        return None
    ix=np.flatnonzero(opt.x>1e-8)
    q=[Q(float(opt.x[k])).limit_denominator(1000000) for k in ix]
    assert min(q)>0 and all(sum(int(x)*y for x,y in zip(row,q))==int(rhs)
                            for row,rhs in zip(A[:,ix],b))
    return [(atoms[keys[k]][0],str(weight*int(ds[k])/d),
             list(keys[k][1]),int(ds[k])) for k,weight in zip(ix,q)]

proved=list(range(2,15))+[16,18,21,24,26]
missing=[15,17,19,20,22,23,25]
for extra in ([],[15],[25],[15,25]):
    print("Allowing additional sources:",extra,flush=True)
    for i in missing.copy():
        if i in extra: continue
        cert=decompose(i,proved+extra)
        if cert is not None:
            missing.remove(i)
            # Do not reuse conditionally proved targets in a different branch.
            if not extra: proved.append(i)
            print("id",i,"convex decomposition (source, normalized weight, merged numerator, denominator):",cert,flush=True)
    if not extra: print("Unresolved without assumptions:",missing,flush=True)
print("Targets not reduced:",missing,flush=True)

# Exact joint-face diagnostics at the remaining full-facet representatives:
# a weak pair at a tight pole has d_{ij}=4 |B_{ij}| on double flip.
for rid in (15,25):
    d,B=M[rid]
    T=np.array(list(product((-1,1),repeat=B.shape[1])),dtype=np.int64)
    si,ti=np.where(S@B@T.T==d)
    cnt={}
    for i,j in zip(si,ti):
        a,b=S[i],T[j]
        wa=(B@b)==0
        wb=(a@B)==0
        L=(a[:,None]*B*b)[np.ix_(wa,wb)]
        assert (L<=0).all()
        c=Q(2*int(abs(L).sum()),d)
        cnt[c]=cnt.get(c,0)+1
    print("id",rid,"both-pole weak-pair curvature bounds/counts",
          sorted((str(c),n) for c,n in cnt.items()),flush=True)
```
