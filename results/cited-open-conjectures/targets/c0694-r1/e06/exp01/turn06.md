```python
import os
for s in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[s]="1"
import itertools as it, math, time, base64, zlib
import numpy as np
import scipy.linalg as la
import scipy.sparse as sparse
import sympy as sp

start=time.monotonic()
n=16; I=tuple(range(n)); K=(0,5,6); shapes={0:(),4:(4,),5:(5,),6:(4,2)}
def offsets(k):
    j=0
    for s in shapes[k]:
        yield j,s
        j+=s
rot={k:[sum(v,()) for v in it.product(*[
    [tuple(j+(i+t)%s for i in range(s)) for t in range(s)] for j,s in offsets(k)])]
     for k in shapes}
def perm(k,a):
    p=list(I)
    for j,s in offsets(k):
        c=a[j:j+s]
        for x,y in zip(c,c[1:]+c[:1]): p[x]=y
    return p
def desc(p):
    z=set(); cs=[]
    for i in I:
        if p[i]==i or i in z: continue
        c=[]; j=i
        while j not in z: z.add(j); c.append(j); j=p[j]
        cs.append(tuple(c))
    cs.sort(key=lambda c:(-len(c),c))
    return tuple(map(len,cs)),sum(cs,())
rep={}; tab={}
for h in shapes:
    for k in shapes:
        d={}; rr=[]
        for r in range(min(h,k)+1):
            for pos in it.combinations(range(k),r):
                for vs in it.permutations(range(h),r):
                    pat=[h]*k
                    for j,v in zip(pos,vs): pat[j]=v
                    pat=tuple(pat)
                    if pat in d: continue
                    idx=len(rr); new=iter(range(h,n))
                    rr.append(tuple(next(new) if j==h else j for j in pat))
                    for f in rot[h]:
                        y=tuple(h if j==h else f[j] for j in pat)
                        for g in rot[k]: d[tuple(y[j] for j in g)]=idx
        arr=np.full((h+1)**k,-1,np.int32)
        for pat,idx in d.items():
            code=0
            for j in pat: code=code*(h+1)+j
            arr[code]=idx
        rep[h,k]=rr; tab[h,k]=arr
def orb(h,a,k,b):
    f={v:i for i,v in enumerate(a)}; code=0
    for j in b: code=code*(h+1)+f.get(j,h)
    return int(tab[h,k][code])
nodes=[(h,k,i) for h in K for k in K for i in range(len(rep[h,k]))]
Z=(-1,-1,-1); parent={v:v for v in nodes+[Z]}
def root(v):
    while parent[v]!=v:
        parent[v]=parent[parent[v]]; v=parent[v]
    return v
def join(i,j):
    i,j=root(i),root(j); parent[max(i,j)]=min(i,j)
for v in nodes:
    h,k,i=v; a=tuple(range(h)); b=rep[h,k][i]
    join(v,(k,h,orb(k,b,h,a)))
    p=perm(h,a); q=perm(k,b); inv=[0]*n; dif=[0]*n
    for j in I: inv[p[j]]=j; dif[p[j]]=q[j]
    shape,c=desc(dif)
    if shape in ((3,),(2,2)): join(v,Z)
    elif shape in ((),(5,),(4,2)):
        u=len(c); join(v,(h,u,orb(h,desc(inv)[1],u,c)))
live=sorted({root(v) for v in nodes}-{root(Z)})
vid={u:i for i,u in enumerate(live)}; D=len(live)
var={(h,k):np.array([vid.get(root((h,k,i)),-1) for i in range(len(rep[h,k]))])
     for h in K for k in K}
marg=[int(var[0,k][0]) for k in K]
def hits(q):
    outside=[u for u in I if u not in q]
    for j in range(4):
        for u in outside: yield 5,q[:j+1]+(u,)+q[j+1:]
    for uv in it.combinations(outside,2): yield 6,q+uv
E=[np.eye(D,dtype=int)[j] for j in marg]; b=[114,1,1]
for h in K:
    a=tuple(range(h))
    for q in rep[h,4]:
        row=np.zeros(D,int)
        for k,c in hits(q):
            j=var[h,k][orb(h,a,k,c)]
            if j>=0: row[j]+=1
        row[marg[K.index(h)]]-=1
        E.append(row); b.append(0)
E=np.array(E); b=np.array(b)
slots={}
for k in (5,6):
    ix=[v for v in it.permutations(range(k))
        if all(v[j]==min(v[j:j+s]) for j,s in offsets(k))]
    slots[k]=np.ascontiguousarray(
        np.array(list(it.combinations(I,k)),np.int8)[:,np.array(ix)].reshape(-1,k).T)
def ovec(h,a,k,t):
    f=np.full(n,h,np.int32); f[list(a)]=np.arange(h)
    v=slots[k]; code=np.zeros(v.shape[1],np.int32)
    for col in v: code*=h+1; code+=f[col]
    return t[code]
vt={}
for h in (5,6):
    for k in (5,6):
        w=var[h,k].copy(); w[w<0]=D
        vt[h,k]=np.array(w[tab[h,k]],np.int32)
def block(pin):
    pinlist=tuple(range(pin))
    keys=[(k,i) for k in (5,6) for i in range(len(rep[pin,k]))]
    d=len(keys)
    cls={k:ovec(pin,pinlist,k,tab[pin,k]) for k in (5,6)}
    size=np.concatenate([np.bincount(cls[k]) for k in (5,6)])
    inc=np.zeros((d,len(rep[pin,4])),int); rows=[]
    for i,(h,u) in enumerate(keys):
        a=rep[pin,h][u]
        nbr=[a[:j]+a[j+1:] for j in range(5)] if h==5 else [a[:4]]
        for q in nbr: inc[i,orb(pin,pinlist,4,q)]+=1
        for k in (5,6):
            v=ovec(h,a,k,vt[h,k])
            ct=np.bincount(cls[k]*(D+1)+v,minlength=(D+1)*len(rep[pin,k])).reshape(-1,D+1)
            rows.append(sparse.csr_matrix(ct[:,:D],dtype=np.int32))
    raw=sparse.vstack(rows,format="csr"); s=np.sqrt(size)
    F=raw.multiply((s[:,None]/s[None,:]).ravel()[:,None]).tocsr()
    U=la.null_space((s[:,None]*inc).T)
    print("full quotient",pin,"orbits",d,"expected covariance nullity",d-U.shape[1],
          "nonzero coefficients",raw.nnz,"elapsed",round(time.monotonic()-start,1),flush=True)
    return raw,size,inc,F,np.outer(s,s)/114,U
blocks=[block(pin) for pin in (5,6)]
# For a conjugation-invariant matrix, testing both of these fixed spaces is
# sufficient: any nonzero negative spectral projector has a nonzero column,
# fixed by the stabilizer of that column's index.
scale=10.
weight=scale**2*np.eye(D)
for raw,size,inc,F,C,U in blocks: weight+=(F.T@F).toarray()
scol=np.sqrt(weight.diagonal())
A=E/scol
H=la.null_space(A)
ref=np.full(D,1/114); ref[marg]=[114,1,1]
x0=ref+la.lstsq(A,b-E@ref)[0]/scol
H=H/scol[:,None]
chol=la.cho_factor(H.T@weight@H)
assert np.max(abs(E@x0-b))<1e-8
offset=[(F@x0).reshape(C.shape)-C for raw,size,inc,F,C,U in blocks]
def proj(v,z):
    g=scale**2*(z-x0)
    for vv,off,(_,_,_,F,_,_) in zip(v,offset,blocks): g+=F.T@(vv-off).ravel()
    return x0+H@la.cho_solve(chol,H.T@g)
def exactify(x):
    T=sp.Matrix(E); piv=list(T.rref()[1]); ind=list(T.T.rref()[1])
    fr=[j for j in range(D) if j not in piv]
    scale0=10**11
    nums=[round(x[j]*scale0) for j in fr]
    vals=sp.Matrix([sp.Rational(v,scale0) for v in nums])
    dep=T.extract(ind,piv).inv()*(sp.Matrix(b[ind].tolist())-T.extract(ind,fr)*vals)
    z=[0]*D
    for j,v in zip(fr,vals): z[j]=v
    for j,v in zip(piv,dep): z[j]=v
    den=int(sp.ilcm(114,*[v.q for v in z]))
    zz=np.array([int(v*den) for v in z],object)
    assert np.all(E.astype(object)@zz==b.astype(object)*den)
    if min(z)<0 or max(z[3:])>1: return False
    for pin,(raw,size,inc,F,C,U) in zip((5,6),blocks):
        d=len(size); s=size.astype(object)
        # Exact sparse multiply by one integer vector, with arbitrary precision.
        obj=raw.data.astype(object)*zz[raw.indices]
        prefix=np.empty(len(obj)+1,object); prefix[0]=0
        np.cumsum(obj,out=prefix[1:])
        Q=np.diff(prefix[raw.indptr]).reshape(d,d)-(den//114)*s[None,:]
        B=Q*s[:,None]
        assert np.array_equal(B,B.T) and np.all(B@inc.astype(object)==0)
        # One (4,2) orbit with a single 4-cycle neighbor for each column of inc.
        deleted=[]
        for i in range(inc.shape[1]):
            cand=np.flatnonzero((inc[:,i]==1)&(inc.sum(axis=1)==1))
            deleted.append(cand[np.argmax(size[cand])])
        assert np.array_equal(inc[deleted],np.eye(len(deleted)))
        keep=np.setdiff1d(np.arange(d),deleted)
        M=B[np.ix_(keep,keep)]
        L=la.cholesky(np.asarray(M/den,float),lower=True)
        W=np.rint(2**36*la.solve_triangular(L,np.eye(len(keep)),lower=True)).astype(np.int64).astype(object)
        assert np.all(W.diagonal()>0)
        Y=(W@M)@W.T
        gap=2*Y.diagonal()-np.sum(abs(Y),axis=1)
        if min(gap)<=0: return False
        print("EXACT pin",pin,"rank",len(keep),"positive integer dominance margin",min(gap),flush=True)
    print("EXACT full covariance PSD; 114 M common denominator",den,
          "free entries times 10^11, zlib/base85 CSV:",
          base64.b85encode(zlib.compress(",".join(map(str,nums)).encode(),9)).decode(),flush=True)
    return True
v=[U@U.T for _,_,_,_,_,U in blocks]; z=ref.copy()
for step in range(3501):
    x=proj(v,z)
    va=[(F@x).reshape(C.shape)-C for _,_,_,F,C,U in blocks]
    if step in (0,1,5,10,25,50,100,200,500,1000,2000,3500) or step%100==0:
        eig=[la.eigvalsh(U.T@B@U,subset_by_index=[0,0])[0]
             for B,(_,_,_,_,_,U) in zip(va,blocks)]
        if step<=200 or step%500==0 or min(eig)>1e-6:
            print("step, least entry, least eigenvalues outside cover kernel",step,min(x),eig,flush=True)
        if min(x)>1e-9 and min(eig)>1e-6 and exactify(x): break
    for j,(raw,size,inc,F,C,U) in enumerate(blocks):
        Y=2*va[j]-v[j]
        B=U.T@Y@U; e,V=la.eigh(B)
        bad=e<0.00005
        if np.any(bad):
            P=U@V[:,bad]
            correction=(P*(0.00005-e[bad]))@P.T
        else: correction=0
        # Both reflection arguments lie in the incidence-kernel complement.
        v[j]=va[j]+correction
    zz=np.clip(2*x-z,1e-7,1); zz[marg]=[114,1,1]
    z+=zz-x
    if time.monotonic()-start>252:
        print("time stop; no infeasibility inference",step,flush=True)
        break
```
