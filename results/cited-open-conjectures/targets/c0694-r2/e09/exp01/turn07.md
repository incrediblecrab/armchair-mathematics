```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from collections import Counter
from functools import cache
from itertools import permutations, combinations
from math import perm, factorial, prod, lcm
from time import monotonic
import numpy as np
import sympy as sp
from scipy import sparse
from scipy.linalg import qr, solve_triangular, lstsq

start = monotonic()
X=((),(5,),(4,2),(3,3),(3,2,2),(2,2,2,2))
Q=((4,),(3,2),(2,2,2))
@cache
def seg(c): return tuple((sum(c[:i]),a) for i,a in enumerate(c))
@cache
def cent(c): return prod(a**b*factorial(b) for a,b in Counter(c).items())
def size(c): return perm(16,sum(c))//cent(c)
@cache
def gens(c):
    out=[]
    for i,(j,a) in enumerate(seg(c)):
        p=list(range(256)); p[1+j:1+j+a]=list(range(j+2,j+a+1))+[j+1]; out.append(bytes(p))
        if i and c[i-1]==a:
            p=list(range(256))
            for h in range(1+j,1+j+a): p[h],p[h-a]=p[h-a],p[h]
            out.append(bytes(p))
    return out
def canon(c,u):
    v=[]
    for j,a in seg(c):
        t=u[j:j+a]; v.append((-a,min(t[i:]+t[:i] for i in range(a))))
    return b''.join(t for a,t in sorted(v))
def orbits(D):
    R=[]; L={}; sz=[]
    for c in X:
        for d in D:
            V={}; L[c,d]=V; roots={bytes(sum(c))}
            while roots:
                nxt=set()
                for u in sorted(roots):
                    if u in V: continue
                    i=len(R); R.append((c,d,u)); V[u]=i; stack=[u]; cnt=0
                    while stack:
                        z=stack.pop(); cnt+=1
                        for g in gens(d):
                            t=canon(c,z.translate(g))
                            if t not in V: V[t]=i; stack.append(t)
                    sz.append(cnt*cent(c)//cent(tuple(a for j,a in seg(c) if not any(u[j:j+a]))))
                    for j,v in enumerate(u):
                        if not v:
                            for h in range(1,sum(d)+1):
                                if h not in u: nxt.add(canon(c,u[:j]+bytes([h])+u[j+1:]))
                roots=nxt
    return R,L,sz
def make(c,v):
    x=list(range(16))
    for j,a in seg(c):
        for i in range(a): x[v[j+i]]=v[j+(i+1)%a]
    return tuple(x)
def realize(z):
    c,d,u=z; v=[-1]*sum(d)
    for i,t in enumerate(u):
        if t: v[t-1]=i
    j=sum(c)
    for i,t in enumerate(v):
        if t<0: v[i]=j; j+=1
    return make(c,range(sum(c))),make(d,v)
@cache
def desc(p):
    seq=[]; seen=set()
    for i in range(16):
        t=[]; j=i
        while j not in seen: t.append(j); seen.add(j); j=p[j]
        if len(t)>1: seq.append(tuple(t))
    seq.sort(key=lambda t:(-len(t),t))
    return tuple(map(len,seq)),sum(seq,())
def look(e,f):
    c,s=e; d,v=f; a={t:i+1 for i,t in enumerate(v)}
    return L[c,d][canon(c,bytes(a.get(t,0) for t in s))]
def inv(p): return tuple(p.index(i) for i in range(16))
def neighbors(p):
    for i,j in combinations(range(16),2):
        v=list(p); v[i],v[j]=v[j],v[i]; yield tuple(v)
@cache
def parts(t,cap=16):
    return ((),) if not t else tuple((a,)+b for a in range(min(t,cap),0,-1) for b in parts(t-a,a))
def piv(A):
    a=A.astype(np.int64)%32749; ids=[]
    for j in range(a.shape[1]):
        k=len(ids); q=np.flatnonzero(a[k:,j])
        if not len(q): continue
        h=k+q[0]; a[[k,h]]=a[[h,k]]
        a[k,j:]=a[k,j:]*pow(int(a[k,j]),-1,32749)%32749
        a[k+1:,j:]=(a[k+1:,j:]-a[k+1:,j,None]*a[k,j:])%32749
        ids.append(j)
        if len(ids)==len(a): break
    return ids

R,L,sz=orbits(X); mR=len(R)
rev=[]; diff=[]; root=[]; mr=[]; mc=[]; mv=[]; mult=[]
for i,(c,d,u) in enumerate(R):
    e,f=realize(R[i]); E,F=desc(e),desc(f); ei=inv(e); h=desc(tuple(ei[j] for j in f))
    rev.append(look(F,E)); diff.append(h[0]); root.append(look(desc(ei),h) if h[0] in X else -1)
    dom=[j for j,t in enumerate(u) if t]; a=Counter()
    mult.append(size(c)*sz[i]*perm(16-sum(c),sum(d)-len(dom))//cent(d))
    for r in range(len(dom)+1):
        for v in combinations(dom,r):
            w=bytearray(len(u))
            for j in v: w[j]=u[j]
            a[L[c,d][canon(c,bytes(w))]]+=(-1)**(len(dom)-r)
    for j,b in a.items(): mr.append(i); mc.append(j); mv.append(b)
mob=sparse.csr_matrix((mv,(mr,mc)),shape=(mR,mR),dtype=np.int64)
assert sum(mult)==sum(map(size,X))**2

Y={}; B={}; dims=Counter(); off={}
for c in X:
    k=sum(c); gs=[bytes([g[i+1]-1 for i in range(k)]+list(range(k,256))) for g in gens(c)]
    for r in range(k+1):
        V={}; zs=[]; olen=[]
        for z in permutations(range(k),r):
            z=bytes(z)
            if z in V: continue
            j=len(zs); zs.append(z); V[z]=j; st=[z]; v=0
            while st:
                t=st.pop(); v+=1
                for g in gs:
                    w=t.translate(g)
                    if w not in V: V[w]=j; st.append(w)
            olen.append(v)
        m=len(zs); T={}
        for a,b in combinations(range(r),2):
            col=[]
            for z in zs:
                v=bytearray(z); v[a],v[b]=v[b],v[a]; col.append(V[bytes(v)])
            T[a,b]=col
        G=np.zeros((m,m),dtype=np.int64)
        for i,z in enumerate(zs):
            outside=sorted(set(range(k))-set(z))
            for b in range(min(r,k-r)+1):
                coef=(-1)**b*2**r*olen[i]*perm(16-r-b,k-r-b)
                for pos in combinations(range(r),b):
                    for vals in permutations(outside,b):
                        w=bytearray(z)
                        for a,v in zip(pos,vals): w[a]=v
                        G[i,V[bytes(w)]]+=coef
        G//=cent(c); Y[c,r]=(V,np.array(olen))
        for nu in parts(r):
            rows=[list(range(j,j+a)) for j,a in seg(nu)]
            cols=[[v[j] for v in rows if j<len(v)] for j in range(max(nu,default=0))]
            A=np.eye(m,dtype=np.int32)
            for family,sgn in ((rows,1),(cols,-1)):
                for line in family:
                    for b in range(1,len(line)):
                        old=A; A=old.copy()
                        for a in range(b): A+=sgn*old[T[line[a],line[b]]]
            jj=piv(A)
            if not jj: continue
            U=A[:,jj]; ii=piv(U.T); J=sp.Matrix(U[ii,:]).inv()
            den=lcm(*(int(v.q) for v in J))
            W=np.asarray(U.astype(object)@np.asarray(J*den,dtype=object),dtype=np.int64)
            g=int(np.gcd.reduce(np.abs(W).ravel())); W//=g; den//=g
            assert np.array_equal(W@A[ii,:],den*A.astype(np.int64))
            lam=(16-r,)+nu; off[c,lam]=dims[lam]; dims[lam]+=len(ii)
            B[c,lam]=(W,np.array(ii),den,W.T@G@W)
@cache
def perms(s,r): return tuple(permutations(range(s),r))
@cache
def domain(c,slots,r):
    return np.array([Y[c,r][0][bytes(slots[i] for i in p)] for p in perms(len(slots),r)])
@cache
def oi(s,order,r):
    p=perms(s,r); D={v:i for i,v in enumerate(p)}
    return np.array([D[tuple(order[i] for i in v)] for v in p])
@cache
def ext(d,slots,r):
    s=len(slots); k=sum(d); V=Y[d,r][0]; outside=tuple(j for j in range(k) if j not in slots)
    lut={}; rows=[]; ids=[]
    for p in perms(s,r):
        z=bytes(slots[i] for i in p); terms=Counter()
        for b in range(min(r,k-s)+1):
            v=(-1)**b*perm(16-s-b,k-s-b)
            for pos in combinations(range(r),b):
                for vals in permutations(outside,b):
                    w=bytearray(z)
                    for a,t in zip(pos,vals): w[a]=t
                    terms[V[bytes(w)]]+=v
        key=tuple(sorted(terms.items()))
        if key not in lut: lut[key]=len(rows); rows.append(key)
        ids.append(lut[key])
    full=np.zeros((len(rows),len(Y[d,r][1])),dtype=np.int64)
    for i,row in enumerate(rows):
        for j,t in row: full[i,j]=t
    return np.array(ids),{l:full@v[0] for (cc,l),v in B.items() if cc==d and sum(l[1:])==r}
base={}; j=0
for l,m in dims.items(): base[l]=j; j+=m*m
rr=[]; cc=[]; vv=[]
for i,(c,d,u) in enumerate(R):
    dom=tuple(j for j,t in enumerate(u) if t)
    tgt=tuple(u[j]-1 for j in dom); slots=tuple(sorted(tgt)); s=len(dom)
    order=tuple(slots.index(j) for j in tgt)
    for r in range(s+1):
        left=domain(c,dom,r); ids,zs=ext(d,slots,r); right=ids[oi(s,order,r)]
        nr=1+int(ids.max()); nc=len(Y[c,r][1])
        C=np.bincount(left*nr+right,minlength=nc*nr).reshape(nc,nr)
        for l,Z in zs.items():
            if (c,l) not in B: continue
            W,ii,den,H=B[c,l]; ol=Y[c,r][1][ii]; D=lcm(*(int(t) for t in ol))
            V=H.astype(object)@((D//ol)[:,None]*(C[ii,:]@Z)).astype(object)*sz[i]
            D*=den*cent(d); assert not (V%D).any()
            V=np.asarray(V//D,dtype=np.int64); a,b=np.nonzero(V)
            rr.extend(base[l]+(a+off[c,l])*dims[l]+b+off[d,l])
            cc.extend([i]*len(a)); vv.extend(V[a,b])
A=(sparse.csr_matrix((vv,(rr,cc)),shape=(mR,mR))@mob).tocsr()
A.eliminate_zeros(); assert A.nnz==507324
eye=A@np.array([not h for h in diff],dtype=np.int64)
par=list(range(mR))
def find(i):
    while i!=par[i]: par[i]=par[par[i]]; i=par[i]
    return i
def union(i,j):
    i,j=find(i),find(j); par[max(i,j)]=min(i,j)
for i in range(mR):
    union(i,rev[i])
    if root[i]>=0: union(i,root[i])
ids=sorted(set(map(find,range(mR)))); idx=np.array([ids.index(find(i)) for i in range(mR)])
S=sparse.csr_matrix((np.ones(mR,dtype=np.int64),(np.arange(mR),idx)),shape=(mR,len(ids)))
E=np.zeros((772,len(ids)),dtype=np.int32); ct=[]
for i,z in enumerate(orbits(Q)[0]):
    e,q=realize(z); x=desc(e); ct.append(x[0])
    for f in neighbors(q):
        y=desc(f)
        if y[0] in X: E[i,idx[look(x,y)]]+=1
@cache
def chi(l,mu):
    if not mu: return int(not l)
    b=tuple(v+len(l)-1-i for i,v in enumerate(l)); r=mu[0]; ans=0
    for v in b:
        w=v-r
        if w<0 or w in b: continue
        t=sorted((set(b)-{v})|{w},reverse=True)
        nu=tuple(z for i,u in enumerate(t) if (z:=u-len(t)+1+i))
        ans+=(-1)**sum(w<u<v for u in b)*chi(nu,mu[1:])
    return ans
ls=[l for l in parts(16) if l>=tuple(sum(a>j for a in l) for j in range(l[0]))
    and sum(a*(a-1-2*i) for i,a in enumerate(l))==0]
w=[sp.Rational(4620,47281)]*5+[sp.Rational(167195,1134744),sp.Rational(252308,709215)]
p={}
for part in parts(16):
    if (16-len(part))%2==0:
        c=tuple(t for t in part if t>1)
        p[c]=sp.Rational(1,120)+sum(v*chi(l,part)/chi(l,(1,)*16) for v,l in zip(w,ls))
bad=((3,),(2,2))
assert p[()]==1 and all(p[c]==0 for c in bad) and all(0<=v<=1 for v in p.values())
for part in parts(16):
    if (16-len(part))%2:
        assert sum(p[desc(f)[0]] for f in neighbors(make(part,range(16))))==1
fix={}
for i,(c,d,u) in enumerate(R):
    if not c: fix[idx[i]]=p[d]
    if not diff[i]: fix[idx[i]]=p[c]
    if diff[i] in bad: fix[idx[i]]=0
fi=np.array(sorted(fix)); fr=np.array(sorted(set(range(len(ids)))-set(fi)))
x=np.zeros(len(ids)); x[fi]=[float(fix[j]) for j in fi]
U=E[:,fr]; rhs=np.array([float(p[c]) for c in ct])-E@x
jj=piv(U.T); Ua=U[jj].astype(float); rhs=rhs[jj]
freq=np.bincount(idx,weights=mult)
outer=np.array([float(p[c]*p[d]) for c,d,u in R])
target=(np.bincount(idx,weights=outer*mult)/freq)[fr]
x[fr]=target+lstsq(Ua,rhs-Ua@target,lapack_driver="gelsy")[0]
Z=qr(Ua.T,mode="full")[0][:,len(jj):].copy()
assert Z.shape==(1421,804)
P=np.array([float(p[c]) for c in diff])
cap=np.ones(len(ids))
np.minimum.at(cap,idx,P)
assert np.all(x[fi]>=0) and np.all(x[fi]<=cap[fi])
T=(A@S).tocsr()
raw=T[:,fr]@Z
lo=A@(x[idx]-outer); hi=A@(P-x[idx])
rng=np.random.default_rng(763982)
probe=rng.normal(size=(Z.shape[1],3))*1e-5
AA=[]; zz=[]; blocks=[]; ranks=[[],[]]; at=0
for side,startval in enumerate((lo,hi)):
    for l,m in dims.items():
        sl=slice(base[l],base[l]+m*m)
        H=eye[sl].reshape(m,m)
        V=solve_triangular(np.linalg.cholesky(H),np.eye(m),lower=True)
        for c in X:
            if (c,l) in B:
                j=off[c,l]; V[j:j+len(B[c,l][1])]/=float(p[c])**.5
        def trans(a):
            b=np.einsum("ia,abk,jb->ijk",V,a.reshape(m,m,-1),V,optimize=True)
            return (b+b.transpose(1,0,2))*.5
        h=trans(startval[sl])[:,:,0]
        g=trans(raw[sl])*(1-2*side)
        hp=(g.reshape(m*m,-1)@probe).reshape(m,m,3)
        mats=[h]+[hp[:,:,j] for j in range(3)]
        F=np.concatenate([a/max(1e-30,np.linalg.norm(a)) for a in mats if np.linalg.norm(a)>1e-8],axis=1) if any(np.linalg.norm(a)>1e-8 for a in mats) else np.zeros((m,1))
        v,s,_=np.linalg.svd(F,full_matrices=False)
        basis=v[:,s>1e-9]
        r=basis.shape[1]; ranks[side].append(r)
        if not r: continue
        z=basis.T@h@basis
        a=np.einsum("ai,abk,bj->ijk",basis,g,basis,optimize=True)
        AA.append(a.reshape(r*r,-1)); zz.append(z.ravel())
        blocks.append((slice(at,at+r*r),r)); at+=r*r
AA.append(10000*Z); zz.append(10000*x[fr])
G=np.vstack(AA); z0=np.concatenate(zz); del AA,zz
qg,rg=qr(G,mode="economic")
print("compressed ranks M-pp' and P-M",ranks,flush=True)
print("cone projection dimensions",G.shape,"initial coverage error",np.max(abs(E@x-np.array([float(p[c]) for c in ct]))),flush=True)
floor=.003
def cone(s):
    out=s.copy(); margin=1e50
    for sl,r in blocks:
        v,u=np.linalg.eigh(s[sl].reshape(r,r))
        margin=min(margin,float(v[0]))
        sel=v<floor
        if sel.any():
            u=u[:,sel]
            out[sl]+=(u*(floor-v[sel])) .dot(u.T).ravel()
    coord=s[at:]; upper=cap[fr]*10000
    margin=min(margin,float(coord.min()),float((upper-coord).min()))
    out[at:]=np.clip(coord,floor,upper-floor)
    return out,margin

s=z0.copy()
for it in range(1,5501):
    b,_=cone(s)
    t=qg.T@(2*b-s-z0)
    a=z0+qg@t
    s+=a-b
    if it<=4 or it%25==0:
        _,mar=cone(a)
        if it<=4 or it%250==0 or mar>floor/4:
            print("DR",it,"minimum joint reduced slack",mar,"step",np.linalg.norm(a-b),"seconds",round(monotonic()-start,1),flush=True)
        if mar>floor/4 or monotonic()-start>225: break
x[fr]+=Z@solve_triangular(rg,t)
print("free min/max",x[fr].min(),x[fr].max(),"cap slack",(cap[fr]-x[fr]).min(),"coverage residual",np.max(abs(E@x-np.array([float(p[c]) for c in ct]))),flush=True)

# Reconstruct without relying on numerical eigenspaces. Use independent
# integer coverage rows and pivot columns; snap only nonpivot coordinates.
if mar>floor/4:
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    ic=qr(Ua,mode="economic",pivoting=True)[2][:len(jj)]
    jf=np.array(sorted(set(range(len(fr)))-set(ic)))
    den=lcm(*(int(v.q) for v in p.values()),10**15)
    exact=np.zeros(len(ids),dtype=object)
    for j,v in fix.items(): exact[j]=int(v*den)
    exact[fr[jf]]=[round(v*10**15)*(den//10**15) for v in x[fr[jf]]]
    rhsI=np.array([int(p[ct[i]]*den) for i in jj],dtype=object)-E[jj].astype(object)@exact
    # Sparse fraction-free elimination; a single RHS is cheaper than an inverse.
    C=DomainMatrix.from_Matrix(sp.SparseMatrix(U[jj][:,ic])).convert_to(ZZ).to_sparse()
    d=DomainMatrix.from_Matrix(sp.SparseMatrix(list(rhsI))).convert_to(ZZ).to_sparse()
    print("rational reconstruction starting",round(monotonic()-start,1),flush=True)
    sol,div=C.solve_den_rref(d)
    div=int(div); exact*=div
    exact[fr[ic]]=[int(v) for v in sol.to_Matrix()]
    den*=div
    if den<0: den=-den; exact=-exact
    assert np.array_equal(E.astype(object)@exact,np.array([int(p[c]*den) for c in ct],dtype=object))
    assert all(0<=exact[idx[i]]<=p[c]*den for i,c in enumerate(diff))
    def apply_exact(v):
        out=[]
        for j in range(A.shape[0]):
            a,b=A.indptr[j:j+2]
            out.append(sum(int(t)*v[i] for i,t in zip(A.indices[a:b],A.data[a:b])))
        return out
    def psdrank(B):
        a=[list(map(int,row)) for row in B]
        r=0; prev=1
        while a:
            assert all(a[i][i]>=0 for i in range(len(a))),("negative diagonal",r)
            i=next((i for i in range(len(a)) if a[i][i]>0),None)
            if i is None:
                assert not any(any(row) for row in a),("zero diagonal nonzero row",r)
                return r
            if i:
                a[0],a[i]=a[i],a[0]
                for row in a: row[0],row[i]=row[i],row[0]
            z=a[0][0]
            a=[[(z*a[i][j]-a[i][0]*a[0][j])//prev for j in range(1,len(a))] for i in range(1,len(a))]
            prev=z; r+=1
        return r
    for name,v in (("M",exact[idx]),("P-M",[int(p[c]*den)-exact[idx[i]] for i,c in enumerate(diff)])):
        result=apply_exact(v); ranks=[]
        for l,m in dims.items():
            b=base[l]; mat=np.array(result[b:b+m*m],dtype=object).reshape(m,m)
            assert np.array_equal(mat,mat.T)
            ranks.append(psdrank(mat))
        print("EXACT PSD",name,"ranks",ranks,flush=True)
    from hashlib import sha256
    from math import gcd
    g=gcd(den,*exact)
    enc=",".join(map(str,[den//g]+[a//g for a in exact])).encode()
    print("EXACT JOINT FEASIBILITY; denominator bits",(den//g).bit_length(),"canonical vector SHA256",sha256(enc).hexdigest(),flush=True)
```
