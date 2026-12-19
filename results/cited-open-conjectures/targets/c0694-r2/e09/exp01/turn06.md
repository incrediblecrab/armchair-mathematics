```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
from collections import Counter
from functools import cache
from itertools import permutations, combinations
from math import perm, factorial, prod, lcm
import numpy as np
import sympy as sp
from scipy import sparse
from scipy.linalg import block_diag, null_space, lstsq, solve_triangular
from scipy.optimize import linprog
from time import monotonic
start=monotonic()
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
    assert look(E,F)==i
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
def conj(l): return tuple(sum(t>j for t in l) for j in range(max(l)))
ls=[l for l in parts(16) if l>=conj(l) and sum(a*(a-1-2*i) for i,a in enumerate(l))==0]
allc=[tuple(t for t in l if t>1) for l in parts(16)]
even=[c for c in allc if sum(t-1 for t in c)%2==0]
bad=((3,),(2,2))
H=sp.Matrix([[sp.Rational(chi(l,c+(1,)*(16-sum(c))),chi(l,(1,)*16)) for l in ls] for c in even])
b0=sp.Rational(1,120)
constraint=[even.index(c) for c in ((),)+bad]
D=H[constraint,:]; d=sp.Matrix([1-b0,-b0,-b0])
freec=[i for i,c in enumerate(even) if c not in bad and c]
h=np.array(H,float)
# Maximize a common relative lower bound for weights and nonconflict p.
k=len(ls)
ub=np.r_[np.c_[-np.eye(k),np.ones(k)/k],np.c_[-h[freec],np.ones(len(freec))/120]]
res=linprog([0]*k+[-1],A_ub=ub,b_ub=[0]*k+[1/120]*len(freec),
            A_eq=np.c_[np.array(D,float),np.zeros(3)],b_eq=np.array(d,float).ravel(),
            bounds=(0,None),method="highs")
assert res.success,res.message
# Make the pair vector exactly rational on its affine space.
rref,J=D.rref(); rows=piv(np.array(D*int(lcm(*(int(v.q) for v in D))),dtype=np.int64).T)
F=[i for i in range(k) if i not in J]
w=sp.zeros(k,1)
for i in F: w[i]=sp.Rational(float(res.x[i])).limit_denominator(10**7)
for i,v in zip(J,D[rows,J].inv()*(d-D*w)[rows,:]): w[i]=v
p=dict(zip(even,H*w+sp.ones(len(even),1)*b0))
assert D*w==d and min(w)>0 and min(p[c] for c in even if c not in bad)>0
assert all(sum(p[desc(f)[0]] for f in neighbors(make(c,range(sum(c)))))==1 for c in allc if c not in even)
print("exact positive Fourier weights",list(zip(ls,w)),"p on shell",[p[c] for c in X],flush=True)

fix={}
for i,(c,d,u) in enumerate(R):
    if not c: fix[idx[i]]=p[d]
    if not diff[i]: fix[idx[i]]=p[c]
    if diff[i] in bad: fix[idx[i]]=0
fi=np.array(sorted(fix)); fr=np.array(sorted(set(range(len(ids)))-set(fi)))
x=np.zeros(len(ids)); x[fi]=[float(fix[j]) for j in fi]
U=E[:,fr]; rhs=np.array([float(p[c]) for c in ct])-E@x
jj=piv(U.T); U=U[jj].astype(float); rhs=rhs[jj]
print("free M",len(fr),"independent coverage rows",len(jj),flush=True)
freq=np.bincount(idx,weights=mult)
pr=np.array([float(p[c]*p[d]) for c,d,u in R])
target=np.bincount(idx,weights=pr*mult)/freq
P=A@np.array([float(p[c]) for c in diff])
T=(A@S).tocsr()
def normblock(v,l):
    m=dims[l]; j=base[l]; sl=slice(j,j+m*m)
    C=np.linalg.cholesky(eye[sl].reshape(m,m))
    k=solve_triangular(C,v[sl].reshape(m,m),lower=True)
    k=solve_triangular(C,k.T,lower=True)
    return (k+k.T)*.5
def spectrum(z):
    V=T@z; ans=[]
    for mat in (V,P-V):
        ev=[np.linalg.eigvalsh(normblock(mat,l)) for l in dims]
        ans.append((sum((a < -1e-8).sum() for a in ev),
                    sorted((round(float(a[0]),8),l) for a,l in zip(ev,dims))[:3]))
    return ans
for power in (0.,.25,.5,1.):
    v=freq[fr]**(-power/2)
    a=U*v
    x[fr]=target[fr]+v*lstsq(a,rhs-U@target[fr],cond=1e-13,lapack_driver="gelsy")[0]
    err=np.max(abs(E@x-np.array([float(p[c]) for c in ct])))
    print("weighted affine projection",power,"coverage error",err,"free range",x[fr].min(),x[fr].max(),
          "negative spectra",spectrum(x),flush=True)
print("seconds",round(monotonic()-start,1),flush=True)
```
