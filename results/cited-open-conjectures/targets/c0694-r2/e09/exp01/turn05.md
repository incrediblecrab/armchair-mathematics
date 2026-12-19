```python
from collections import Counter
from functools import cache
from itertools import permutations, combinations
from math import factorial, perm, prod, lcm
from time import monotonic
import numpy as np
import sympy as sp
from scipy import sparse
from scipy.optimize import linprog

start=monotonic()
X=((),(5,),(4,2),(3,3),(3,2,2),(2,2,2,2))
Q=((4,),(3,2),(2,2,2))
n=16
@cache
def seg(c):
    return tuple((sum(c[:i]),a) for i,a in enumerate(c))
@cache
def cent(c):
    return prod(a**v*factorial(v) for a,v in Counter(c).items())
def size(c):
    return perm(n,sum(c))//cent(c)
@cache
def gens(c):
    out=[]
    for i,(j,a) in enumerate(seg(c)):
        p=list(range(256))
        p[1+j:1+j+a]=list(range(j+2,j+a+1))+[j+1]
        out.append(bytes(p))
        if i and c[i-1]==a:
            p=list(range(256))
            for h in range(1+j,1+j+a):
                p[h],p[h-a]=p[h-a],p[h]
            out.append(bytes(p))
    return out
def canon(c,u):
    v=[]
    for j,a in seg(c):
        t=u[j:j+a]
        v.append((a,min(t[i:]+t[:i] for i in range(a))))
    return b''.join(t for a,t in sorted(v,key=lambda z:(-z[0],z[1])))
def orbitals(D):
    R=[]; L={}; sizes=[]
    for c in X:
        for d in D:
            V={}; L[c,d]=V; roots={bytes(sum(c))}
            while roots:
                nxt=set()
                for u in sorted(roots):
                    if u in V: continue
                    i=len(R); R.append((c,d,u))
                    V[u]=i; stack=[u]; cnt=0
                    while stack:
                        z=stack.pop(); cnt+=1
                        for g in gens(d):
                            t=canon(c,z.translate(g))
                            if t not in V: V[t]=i; stack.append(t)
                    empty=tuple(a for j,a in seg(c) if not any(u[j:j+a]))
                    sizes.append(cnt*cent(c)//cent(empty))
                    for j,v in enumerate(u):
                        if not v:
                            for h in range(1,sum(d)+1):
                                if h not in u:
                                    nxt.add(canon(c,u[:j]+bytes([h])+u[j+1:]))
                roots=nxt
    return R,L,sizes
def make(c,v):
    x=list(range(n))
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
    for i in range(n):
        if i in seen: continue
        t=[]; j=i
        while j not in seen:
            t.append(j); seen.add(j); j=p[j]
        if len(t)>1: seq.append(tuple(t))
    seq.sort(key=lambda t:(-len(t),t))
    return tuple(map(len,seq)),sum(seq,())
def look(e,f):
    c,s=e; d,v=f; a={t:i+1 for i,t in enumerate(v)}
    return L[c,d][canon(c,bytes(a.get(t,0) for t in s))]
def inv(p):
    a=list(p)
    for i,j in enumerate(p): a[j]=i
    return tuple(a)
def neighbors(p):
    for i,j in combinations(range(n),2):
        v=list(p); v[i],v[j]=v[j],v[i]
        yield tuple(v)
@cache
def parts(t,cap=16):
    return ((),) if not t else tuple((a,)+b for a in range(min(t,cap),0,-1)
                                      for b in parts(t-a,a))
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

R,L,sz=orbitals(X)
assert len(R)==3133
rev=[]; diff=[]; root=[]; mr=[]; mc=[]; mv=[]
for i,(c,d,u) in enumerate(R):
    e,f=realize(R[i]); E,F=desc(e),desc(f)
    assert look(E,F)==i
    rev.append(look(F,E))
    ei=inv(e); h=desc(tuple(ei[j] for j in f))
    diff.append(h[0]); root.append(look(desc(ei),h) if h[0] in X else -1)
    dom=[j for j,t in enumerate(u) if t]
    a=Counter()
    for r in range(len(dom)+1):
        for v in combinations(dom,r):
            w=bytearray(len(u))
            for j in v: w[j]=u[j]
            a[L[c,d][canon(c,bytes(w))]]+=(-1)**(len(dom)-r)
    for j,b in a.items(): mr.append(i); mc.append(j); mv.append(b)
mob=sparse.csr_matrix((mv,(mr,mc)),shape=(len(R),len(R)),dtype=np.int64)
print("orbit/Mobius",len(R),mob.nnz,round(monotonic()-start,1),flush=True)

Y={}; B={}; dims=Counter(); offsets={}
for c in X:
    k=sum(c)
    gs=[bytes([g[i+1]-1 for i in range(k)]+list(range(k,256))) for g in gens(c)]
    for r in range(k+1):
        V={}; zrep=[]; olen=[]
        for z in permutations(range(k),r):
            z=bytes(z)
            if z in V: continue
            j=len(zrep); zrep.append(z); V[z]=j; st=[z]; v=0
            while st:
                t=st.pop(); v+=1
                for g in gs:
                    w=t.translate(g)
                    if w not in V: V[w]=j; st.append(w)
            olen.append(v)
        m=len(zrep); T={}
        for a,b in combinations(range(r),2):
            col=[]
            for z in zrep:
                v=bytearray(z); v[a],v[b]=v[b],v[a]
                col.append(V[bytes(v)])
            T[a,b]=col
        G=np.zeros((m,m),dtype=np.int64)
        for i,z in enumerate(zrep):
            outside=sorted(set(range(k))-set(z))
            for b in range(min(r,k-r)+1):
                coef=(-1)**b*2**r*olen[i]*perm(n-r-b,k-r-b)
                for pos in combinations(range(r),b):
                    for vals in permutations(outside,b):
                        w=bytearray(z)
                        for a,v in zip(pos,vals): w[a]=v
                        G[i,V[bytes(w)]]+=coef
        assert not (G%cent(c)).any()
        G//=cent(c); assert np.array_equal(G,G.T)
        Y[c,r]=(V,np.array(olen))
        for nu in parts(r):
            rows=[list(range(j,j+a)) for j,a in seg(nu)]
            cols=[[row[j] for row in rows if j<len(row)] for j in range(max(nu,default=0))]
            A=np.eye(m,dtype=np.int32)
            for family,sgn in ((rows,1),(cols,-1)):
                for line in family:
                    for b in range(1,len(line)):
                        old=A; A=old.copy()
                        for a in range(b): A+=sgn*old[T[line[a],line[b]]]
            jj=piv(A)
            if not jj:
                assert not A.any()
                continue
            U=A[:,jj]; ii=piv(U.T)
            J=sp.Matrix(U[ii,:]).inv()
            den=lcm(*(int(v.q) for v in J))
            W=np.asarray(U.astype(object)@np.asarray(J*den,dtype=object),dtype=np.int64)
            g=int(np.gcd.reduce(np.abs(W).ravel()))
            W//=g; den//=g
            assert np.array_equal(W[ii],np.eye(len(ii),dtype=np.int64)*den)
            assert np.array_equal(W@A[ii,:],den*A.astype(np.int64))
            H=W.T@G@W
            assert all(sp.Matrix(H[:j,:j]).det()>0 for j in range(1,len(ii)+1))
            lam=(16-r,)+nu
            offsets[c,lam]=dims[lam]; dims[lam]+=len(ii)
            B[c,lam]=(W,np.array(ii),den,H)
assert sum(v*v for v in dims.values())==3133
print("exact Gram channels",len(dims),max(dims.values()),round(monotonic()-start,1),flush=True)

@cache
def perms(s,r):
    return tuple(permutations(range(s),r))
@cache
def domain_indices(c,slots,r):
    V=Y[c,r][0]
    return np.fromiter((V[bytes(slots[i] for i in p)] for p in perms(len(slots),r)),
                       dtype=np.int32,count=perm(len(slots),r))
@cache
def order_index(s,order,r):
    p=perms(s,r); D={v:i for i,v in enumerate(p)}
    return np.fromiter((D[tuple(order[i] for i in v)] for v in p),dtype=np.int32,count=len(p))
@cache
def extension(d,slots,r):
    s=len(slots); k=sum(d); V=Y[d,r][0]
    outside=tuple(j for j in range(k) if j not in slots)
    lut={}; rows=[]; ids=[]
    for p in perms(s,r):
        z=bytes(slots[i] for i in p); terms=Counter()
        for b in range(min(r,k-s)+1):
            v=(-1)**b*perm(n-s-b,k-s-b)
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
    return np.array(ids,dtype=np.int32),{(16-r,)+nu:full@B[d,(16-r,)+nu][0]
            for nu in parts(r) if (d,(16-r,)+nu) in B}

base={}; j=0
for lam,m in dims.items(): base[lam]=j; j+=m*m
rr=[]; cc=[]; vv=[]
for i,(c,d,u) in enumerate(R):
    dom=tuple(j for j,t in enumerate(u) if t)
    tgt=tuple(u[j]-1 for j in dom); slots=tuple(sorted(tgt)); s=len(dom)
    order=tuple(slots.index(j) for j in tgt)
    for r in range(s+1):
        left=domain_indices(c,dom,r); ids,ext=extension(d,slots,r)
        right=ids[order_index(s,order,r)]
        nr=1+int(ids.max()); nc=len(Y[c,r][1])
        C=np.bincount(left.astype(np.int64)*nr+right,minlength=nc*nr).reshape(nc,nr)
        for lam,Z in ext.items():
            if (c,lam) not in B: continue
            W,ii,den,H=B[c,lam]
            olen=Y[c,r][1][ii]; D=lcm(*(int(t) for t in olen))
            V=H.astype(object)@((D//olen)[:,None]*(C[ii,:]@Z)).astype(object)*sz[i]
            D*=den*cent(d)
            assert not (V%D).any(),(i,c,d,u,lam,D,V)
            V=np.asarray(V//D,dtype=np.int64); a,b=np.nonzero(V)
            rr.extend(base[lam]+(a+offsets[c,lam])*dims[lam]+b+offsets[d,lam])
            cc.extend([i]*len(a)); vv.extend(V[a,b])
K=sparse.csr_matrix((vv,(rr,cc)),shape=(3133,3133),dtype=np.int64)
A=(K@mob).tocsr(); A.eliminate_zeros()
print("inclusive/exact block transform nonzeros",K.nnz,A.nnz,round(monotonic()-start,1),flush=True)
diag=np.array([not h for h in diff],dtype=np.int64)
eye=A@diag; ones=A@np.ones(len(R),dtype=np.int64); tr=np.empty(3133,dtype=int)
for lam,m in dims.items():
    j=base[lam]; tr[j:j+m*m]=j+np.arange(m*m).reshape(m,m).T.ravel()
    expect=np.zeros((m,m),dtype=np.int64)
    for c in X:
        if (c,lam) in B:
            H=B[c,lam][3]; a=offsets[c,lam]; expect[a:a+len(H),a:a+len(H)]=H
    assert np.array_equal(eye[j:j+m*m].reshape(m,m),expect)
    V=[size(c) for c in X]
    expect=np.outer(V,V) if lam==(16,) else np.zeros((m,m))
    assert np.array_equal(ones[j:j+m*m].reshape(m,m),expect)
assert (A[tr,:]!=A[:,rev]).nnz==0
ranks=[]
for c in X:
    ranks.append([])
    for d in X:
        I=[i for i,z in enumerate(R) if z[:2]==(c,d)]; J=[]
        for lam,m in dims.items():
            if (c,lam) in B and (d,lam) in B:
                a=offsets[c,lam]; b=offsets[d,lam]
                J.extend(base[lam]+h*m+k for h in range(a,a+len(B[c,lam][1]))
                         for k in range(b,b+len(B[d,lam][1])))
        assert len(J)==len(I)
        rank=len(piv(A[J,:][:,I].toarray()))
        assert rank==len(I)
        ranks[-1].append(rank)
print("all transpose, identity, constant, rank checks passed",ranks,flush=True)

classes=[tuple(a for a in u if a>1) for u in parts(16)]
even=[u for u in classes if sum(a-1 for a in u)%2==0]
odd=[u for u in classes if u not in even]
par=list(range(len(R)+len(even)))
def find(i):
    while i!=par[i]:
        par[i]=par[par[i]]; i=par[i]
    return i
def union(i,j):
    i,j=find(i),find(j)
    par[max(i,j)]=min(i,j)
def pi(c):
    return len(R)+even.index(c)
for i,(c,d,u) in enumerate(R):
    union(i,rev[i])
    if root[i]>=0: union(i,root[i])
    if not c: union(i,pi(d))
    if not diff[i]: union(i,pi(c))
ids=sorted(set(map(find,range(len(par)))))
idx=[ids.index(find(i)) for i in range(len(par))]
nv=len(ids)
pv={c:idx[pi(c)] for c in even}
def select(cols):
    return sparse.csr_matrix((np.ones(len(cols),dtype=np.int64),(np.arange(len(cols)),cols)),
                             shape=(len(cols),nv))
S=select(idx[:len(R)]); P=select([pv[c] for c in diff])
M0=(A@S).tocsr(); M1=(A@(P-S)).tocsr()
C=[]; rhs=[]
for z in orbitals(Q)[0]:
    e,q=realize(z); E=desc(e); row=Counter()
    for f in neighbors(q):
        F=desc(f)
        if F[0] in X: row[idx[look(E,F)]]+=1
        else: assert sum(a-1 for a in F[0])==2
    row[pv[E[0]]]-=1; C.append(row); rhs.append(0)
assert len(C)==772
for q in odd:
    C.append(Counter(pv[desc(f)[0]] for f in neighbors(make(q,range(sum(q))))))
    rhs.append(1)
def rows(data):
    rr=[]; cc=[]; vv=[]
    for i,row in enumerate(data):
        for j,v in row.items():
            if v: rr.append(i); cc.append(j); vv.append(v)
    return sparse.csr_matrix((vv,(rr,cc)),shape=(len(data),nv),dtype=np.int64)
EQ=rows(C); rhs=np.array(rhs)
pairs=sorted(set(zip(idx[:len(R)],[pv[c] for c in diff])))
UB=select([a for a,b in pairs])-select([b for a,b in pairs])
bounds=np.tile([0.,1.],(nv,1))
for i,c in enumerate(diff):
    if sum(a-1 for a in c)==2: bounds[idx[i],1]=0
for c in [(3,),(2,2)]: bounds[pv[c],1]=0
bounds[pv[()]]=[1,1]
print("joint linear system",EQ.shape,"difference inequalities",len(pairs),
      "PSD maps",M0.nnz,M1.nnz,round(monotonic()-start,1),flush=True)
res=linprog(np.zeros(nv),A_eq=EQ,b_eq=rhs,A_ub=UB,b_ub=np.zeros(len(pairs)),
            bounds=bounds,method="highs")
print("linear pretest only",res.message,flush=True)
if res.success:
    for F in (M0,M1):
        val=F@res.x
        bad=[]
        for lam,m in dims.items():
            j=base[lam]; d=np.sqrt(np.diag(eye[j:j+m*m].reshape(m,m)))
            H=val[j:j+m*m].reshape(m,m)/np.outer(d,d)
            eig=np.linalg.eigvalsh(H)
            if eig[0]<-1e-7: bad.append((float(eig[0]),lam))
        print("violated PSD blocks in LP vertex",len(bad),"worst",min(bad,default=None))
# Runs are isolated. Print a compact copy of the exact setup for subsequent solver runs.
import base64,zlib
from pathlib import Path
src=Path(__file__).read_bytes().split(b"\nres=linprog(")[0]
print("SETUP85",base64.b85encode(zlib.compress(src,9)).decode(),flush=True)
```
