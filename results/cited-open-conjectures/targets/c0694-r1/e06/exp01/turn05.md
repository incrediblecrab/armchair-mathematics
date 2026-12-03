```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time, base64, zlib
from collections import Counter
import numpy as np
import scipy.linalg as la
import sympy as sp

n=16
I=tuple(range(n))
sh={0:(),4:(4,),5:(5,),6:(4,2)}
K=(0,5,6)
def rots(k):
    groups=[]; t=0
    for s in sh[k]:
        v=list(range(t,t+s)); t+=s
        groups.append([tuple(v[j:]+v[:j]) for j in range(s)])
    return [sum(c,()) for c in it.product(*groups)]
def perm(k,a):
    p=list(I); t=0
    for s in sh[k]:
        c=a[t:t+s]; t+=s
        for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return p
def desc(p):
    z=set(); c=[]
    for i in I:
        if p[i]==i or i in z: continue
        v=[]; j=i
        while j not in z: z.add(j); v.append(j); j=p[j]
        c.append(tuple(v))
    c.sort(key=lambda t:(-len(t),t))
    return tuple(map(len,c)),sum(c,())
rep={}; tab={}
for h in sh:
    for k in sh:
        base=h+1; d={}; rr=[]
        for r in range(min(h,k)+1):
            for pos in it.combinations(range(k),r):
                for vals in it.permutations(range(h),r):
                    pat=[h]*k
                    for j,v in zip(pos,vals): pat[j]=v
                    pat=tuple(pat)
                    if pat in d: continue
                    idx=len(rr); new=iter(range(h,n))
                    rr.append(tuple(next(new) if j==h else j for j in pat))
                    for f in rots(h):
                        y=tuple(h if j==h else f[j] for j in pat)
                        for g in rots(k): d[tuple(y[j] for j in g)]=idx
        arr=np.full(base**k,-1,np.int32)
        for pat,idx in d.items():
            code=0
            for j in pat: code=code*base+j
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
    for j in range(4):
        for u in I:
            if u not in q: yield 5,q[:j+1]+(u,)+q[j+1:]
    for uv in it.combinations([u for u in I if u not in q],2):
        yield 6,q+uv
# Unknown x=114 M, with both nonidentity marginals fixed at 1/114.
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
    ix=[]
    for v in it.permutations(range(k)):
        j=0
        for s in sh[k]:
            if min(v[j:j+s])!=v[j]: break
            j+=s
        else: ix.append(v)
    slots[k]=np.array(list(it.combinations(I,k)),np.int8)[:,np.array(ix)].reshape(-1,k)
def ovec(h,a,k):
    f=np.full(n,h,np.int32); f[list(a)]=np.arange(h)
    v=slots[k]; code=np.zeros(len(v),np.int32)
    for j in range(k): code*=h+1; code+=f[v[:,j]]
    return tab[h,k][code]
def block(pin):
    pinlist=tuple(range(pin))
    keys=[(k,i) for k in (5,6) for i in range(len(rep[pin,k]))]
    d=len(keys); start={k:keys.index((k,0)) for k in (5,6)}
    cls={k:ovec(pin,pinlist,k) for k in (5,6)}
    size=np.concatenate([np.bincount(cls[k]) for k in (5,6)])
    G=np.zeros((d,d,D),np.int64); inc=np.zeros((d,len(rep[pin,4])),int)
    for i,(h,u) in enumerate(keys):
        a=rep[pin,h][u]
        nbr=[a[:j]+a[j+1:] for j in range(5)] if h==5 else [a[:4]]
        for q in nbr: inc[i,orb(pin,pinlist,4,q)]+=1
        for k in (5,6):
            nv=len(rep[h,k]); v=ovec(h,a,k)
            ct=np.bincount(cls[k]*nv+v,minlength=nv*len(rep[pin,k])).reshape(-1,nv)
            for w,j in enumerate(var[h,k]):
                if j>=0: G[i,start[k]:start[k]+len(ct),j]+=size[i]*ct[:,w]
    assert np.array_equal(G,G.transpose(1,0,2))
    s=np.sqrt(size)
    U=la.null_space((s[:,None]*inc).T)
    R=np.array([U.T@(g/s[:,None]/s[None,:])@U for g in G.transpose(2,0,1)])
    const=np.outer(s@U,s@U)/114
    print("pin, sum orbits, known kernel rank, reduced size",pin,d,d-U.shape[1],U.shape[1],flush=True)
    return G,size,inc,R,const

G,size,inc,R,C=block(4)
T=sp.Matrix(E); piv=list(T.rref()[1]); ind=list(T.T.rref()[1])
free=[j for j in range(D) if j not in piv]
P=T.extract(ind,piv).inv()
V=P*T.extract(ind,free); y=P*sp.Matrix(b[ind].tolist())
H=np.zeros((D,len(free))); H[free]=np.eye(len(free)); H[piv]=-np.array(V,float)
x0=np.zeros(D); x0[piv]=np.array(y,float).ravel()
def exactify(x):
    den0=10**10
    f=sp.Matrix([sp.Rational(round(x[j]*den0),den0) for j in free])
    z=[0]*D
    for j,v in zip(free,f): z[j]=v
    for j,v in zip(piv,y-V*f): z[j]=v
    den=int(sp.ilcm(114,*[v.q for v in z]))
    zz=np.array([int(v*den) for v in z],object)
    assert np.all(E.astype(object)@zz==b.astype(object)*den)
    if min(z)<0: return False
    # Certify the discarded nullspace exactly; check a principal complement
    # by fraction-free symmetric elimination with strictly positive pivots.
    B=G.astype(object)@zz-(den//114)*np.outer(size.astype(object),size.astype(object))
    assert np.all(B@inc.astype(object)==0)
    deleted=set(sp.Matrix(inc.T).rref()[1])
    keep=[j for j in range(len(size)) if j not in deleted]
    A=B[np.ix_(keep,keep)].copy(); old=1
    for i in range(len(A)):
        a=A[i,i]
        if a<=0:
            print("exact complement pivot failed",i,flush=True); return False
        rest=A[i+1:,i+1:]*a-np.outer(A[i+1:,i],A[i,i+1:])
        assert np.all(rest%old==0)
        A[i+1:,i+1:]=rest//old; old=a
    raw=",".join(str(int(v*10**10)) for v in f)
    print("EXACT feasible stabilizer PSD; rank",len(keep),"denominator",den,
          "free entries times 10^10 (zlib/base85 CSV):",base64.b85encode(zlib.compress(raw.encode(),9)).decode(),
          flush=True)
    return True
# Douglas-Rachford feasibility search on a symmetric block and the scalar
# inequality coordinates. The affine projection preserves all rooted equations.
r=C.shape[0]; ii,jj=np.triu_indices(r); scl=np.where(ii==jj,1.,np.sqrt(2.))
F=R[:,ii,jj].T*scl[:,None]; const=C[ii,jj]*scl
scale=10.
S=np.vstack((F,scale*np.eye(D)))
offset=S@x0-np.r_[const,np.zeros(D)]
Q,L=la.qr(S@H,mode="economic")
initial=np.full(D,1/114); initial[marg]=[114,1,1]
v=np.r_[np.eye(r)[ii,jj]*scl,scale*initial]
t0=time.monotonic(); fdim=len(ii)
print("variables, equality rank, affine dimension",D,len(ind),len(free),flush=True)
for step in range(6001):
    w=Q.T@(v-offset); vA=offset+Q@w
    u=2*vA-v
    B=np.empty((r,r)); B[ii,jj]=B[jj,ii]=u[:fdim]/scl
    eig,U=la.eigh(B)
    margin=0.00003
    B=(U*np.maximum(eig,margin))@U.T
    z=u[fdim:]/scale
    z=np.clip(z,0.00000005,1)
    z[marg]=[114,1,1]
    v+=np.r_[B[ii,jj]*scl,scale*z]-vA
    if step in (0,10,50,100,250,500,1000,2000,4000,6000) or step%200==0:
        x=x0+H@la.solve_triangular(L,w)
        eig=la.eigvalsh(np.einsum("i,ijk->jk",x,R)-C)
        low=min(x); ok=low>-1e-12 and eig[0]>1e-7
        if ok or step in (0,10,50,100,250,500,1000,2000,4000,6000):
            print("iteration, least scalar, least complement eigenvalue",step,low,eig[0],flush=True)
        if ok and exactify(x): break
    if time.monotonic()-t0>195:
        print("iteration limit by time",step,flush=True); break
```
