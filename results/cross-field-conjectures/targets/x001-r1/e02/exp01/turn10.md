```python
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import base64, json, zlib
from itertools import permutations, product
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, diags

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

def canonical(C):
    return tuple(sorted(tuple(map(int,v if next(x for x in v if x)>0 else -v))
                        for v in C.T))

@lru_cache(None)
def orbit(src):
    C=M[src][1]
    return [np.array(b,dtype=np.int64).T for b in sorted({
        canonical(C[list(p)]*s[:,None]) for p in permutations(range(4)) for s in S
    })]

@lru_cache(None)
def allowed(rid,src):
    d,B=M[rid]
    m=B.shape[1]
    T=np.array(list(product((-1,1),repeat=m)),dtype=np.int64)
    si,ti=np.where(S@B@T.T==d)
    ss,tt=S[si],T[ti]
    den=M[src][0]
    atoms=set()
    for C in orbit(src):
        Y=ss@C
        if (abs(Y).sum(axis=1)!=den).any(): continue
        opts=[]
        for y in Y.T:
            vals=y[:,None]*tt
            choices=[(int(j),1) for j in np.flatnonzero((vals>=0).all(axis=0))]
            choices += [(int(j),-1) for j in np.flatnonzero((vals<=0).all(axis=0))]
            if not choices: break
            opts.append(choices)
        if len(opts)!=C.shape[1]: continue
        for assign in product(*opts):
            A=np.zeros_like(B)
            for col,(j,e) in zip(C.T,assign): A[:,j]+=e*col
            atoms.add(tuple(map(int,A.ravel())))
    return sorted(atoms)

def decompose(rid,sources):
    d,B=M[rid]
    keys=[(s,a) for s in sources for a in allowed(rid,s)]
    if not keys: return None
    cols=np.array([list(a)+[M[s][0]] for s,a in keys],dtype=np.int64).T
    target=np.r_[B.ravel(),d]
    opt=linprog(np.zeros(len(keys)),A_eq=cols,b_eq=target,method="highs")
    if not opt.success:
        assert opt.status==2
        return None
    use=np.flatnonzero(opt.x>1e-8)
    q=[Q(float(opt.x[k])).limit_denominator(100000) for k in use]
    assert min(q)>0 and all(sum(int(x)*v for x,v in zip(row,q))==int(y)
                            for row,y in zip(cols[:,use],target))
    return [(keys[k][0],str(v*M[keys[k][0]][0]/d),keys[k][1]) for k,v in zip(use,q)]

known=list(range(1,15))+[16,18,21,24,26]
missing=[15,17,19,20,22,23,25]
for extra in ([],[15],[25],[15,25]):
    for i in missing.copy():
        if i in extra: continue
        cert=decompose(i,known+extra)
        if cert:
            print("id",i,"allowed extra",extra,"cert (source,normalized weight,integer matrix)",cert,flush=True)
            missing.remove(i)
            if not extra: known.append(i)
    print("after extra",extra,"unreduced",missing,flush=True)

# The global tight-space spectrum in turn 8 allows superpositions of
# incompatible classical optima. An exactly tight PRODUCT spinor lives
# on a coordinate cube face all of whose corners are tight. Determine
# whether localizing the second-order Schur certificate to such a face
# removes this obstruction. Do not equate exact-face tests with a uniform
# estimate for nearby product states.
def face_test(rid):
    den,B=M[rid]
    n=4+B.shape[1]
    ix=np.arange(1<<n)
    signs=1-2*((ix[:,None]>>np.arange(n))&1)
    d=den-((signs[:,:4]@B)*signs[:,4:]).sum(axis=1)
    T=np.flatnonzero(d==0); Z=np.flatnonzero(d)
    loc=np.full(len(ix),-1,dtype=int); loc[T]=np.arange(len(T))
    L=840
    ii=[];jj=[];vv=[]
    for i,j in zip(*np.nonzero(B)):
        a,b=1<<int(i),1<<(4+int(j))
        v=ix[(ix&(a|b))==0]
        x,y=np.stack((v,v^a)),np.stack((v^a^b,v^b))
        gap=d[x]+d[y]
        order=(gap>0).astype(int)+(d[x]*d[y]>0)
        pref=gap*(order==order.max(axis=0))
        f=pref.sum(axis=0)
        assert np.all(f>0)
        u=(2*L*pref[0]+f)//(2*f)
        wt=2*B[i,j]*np.stack((u,L-u))
        ii.extend((x.ravel(),y.ravel())); jj.extend((y.ravel(),x.ravel()))
        vv.extend((wt.ravel(),wt.ravel()))
    K=coo_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),
                 shape=(len(ix),len(ix))).tocsr()
    K.eliminate_zeros()
    assert not K[T][:,T].nnz
    H=K[T][:,Z]
    h=lcm(*map(int,set(d[Z])))
    assert int(abs(H).sum(1).max())*int(abs(H).sum(0).max())*h < 2**63
    C=(H@diags(h//d[Z],dtype=np.int64)@H.T).toarray()
    scale=L*L*h*den
    faces={frozenset([int(a)]) for a in T}
    maximal=[]
    while faces:
        nxt=set()
        for f in faces:
            larger=False
            for i in range(n):
                e=1<<i
                if (next(iter(f))^e) in f: continue
                other=frozenset(v^e for v in f)
                if other in faces:
                    nxt.add(f|other)
                    larger=True
            if not larger: maximal.append(f)
        faces=nxt
    worst_row=Q(0); worst_eig=0.; worst_grid=0.
    # Uniform exact spectral bound from ||A^(2^k)||_infty^(1/2^k).
    # Sylvester positivity below checks the rational threshold directly.
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    def pd(D):
        # Symmetric fraction-free elimination; denominator is positive
        # while the leading principal minors are positive.
        A=[[int(x) for x in row] for row in D]
        prev=1
        for k in range(len(A)):
            p=A[k][k]
            if p<=0: return False
            for i in range(k+1,len(A)):
                for j in range(i,len(A)):
                    v=p*A[i][j]-A[i][k]*A[k][j]
                    assert v%prev==0
                    A[i][j]=A[j][i]=v//prev
            prev=p
        return True
    failed=0
    rng=np.random.default_rng(rid)
    worst_info=None
    for face in maximal:
        f=sorted(face)
        J=loc[f]
        A=C[np.ix_(J,J)]
        e=np.linalg.eigvalsh(A/scale)[-1]
        worst_row=max(worst_row,Q(int(abs(A).sum(1).max()),scale))
        worst_eig=max(worst_eig,e)
        if not pd(499*scale*np.eye(len(A),dtype=object)-1000*A.astype(object)):
            failed+=1
        mask=min(f)^max(f)
        active=[i for i in range(n) if mask>>i&1]
        a=rng.uniform(-np.pi,np.pi,(1024,len(active)))
        amps=np.ones((len(a),len(f)))
        for j,k in enumerate(active):
            amps*=np.where((np.array(f)>>k)&1,np.sin(a[:,j,None]),np.cos(a[:,j,None]))
        val=max(np.max(np.sum((amps@(A/scale))*amps,axis=1)),np.diag(A).max()/scale)
        if val>worst_grid: worst_grid=val; worst_info=(min(f),mask)
    print("id",rid,"maximal tight faces",len(maximal),"sizes",sorted(set(map(len,maximal))),
          "worst exact row",str(worst_row),"face spectral %.8f"%worst_eig,
          "face product lower %.8f"%worst_grid,"face base/mask",worst_info,
          "faces failing exact 499/1000 PD test",failed,flush=True)

for rid in (15,17,19,20,22,23,25):
    face_test(rid)
```
