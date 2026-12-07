```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
import itertools as it
from math import gcd, isqrt, lcm, floor, log2
from time import monotonic
import numpy as np
import sympy as sp
from scipy.linalg import qr, eigh, solve_triangular
from scipy.sparse import csr_matrix

start = monotonic()
def say(*x):
    print(round(monotonic()-start,1), *x, flush=True)

N = np.array([[2,0,0,1,0,1],[0,1,1,1,1,0],[0,0,1,0,0,1],
              [1,0,1,0,-1,-1],[1,1,0,-1,0,-1],[0,0,1,-1,0,0]])
N = N[:,[0,2,1,3,5,4]]
sg = np.array([(1,)+q for q in it.product((-1,1), repeat=5)])
scores = abs(sg@N@sg.T)
assert np.array_equal(N,N.T) and scores.max()==10
mask = [sum(1<<int(i) for i in np.flatnonzero(row)) for row in scores==10]
closed = {(1<<32)-1}
for m in mask:
    closed |= {h&m for h in closed}
rect = []
for h in sorted(closed-{0}):
    I = [i for i,m in enumerate(mask) if m&h==h]
    J = [i for i in range(32) if h>>i&1]
    if I: rect.append((I,J))
g = np.zeros((6,6),int)
ii,jj = np.triu_indices(6,1)
g[ii,jj]=g[jj,ii]=np.arange(1,16)
aux = np.array([0,1,4])

def parity(n):
    L = []
    for s in (1,-1):
        X = []
        for i,j in it.combinations_with_replacement(range(n),2):
            if i==j and s==-1: continue
            v = np.zeros((n,n),np.int64)
            v[i,j],v[j,i]=1,s
            X.append(v.ravel())
        L.append(np.array(X).T)
    return L

def signed_span(I):
    H = sp.Matrix(sg[I]).rref()[0]
    U = np.array([[int(v*lcm(*(int(c.q) for c in row))) for v in row]
                  for row in H.tolist() if any(row)],dtype=np.int64).T
    return np.kron(U[aux],U)

def make(mixed):
    if mixed:
        a,i,j=np.indices((6,6,6)).reshape(3,-1)
        x=i*0
        L=[np.kron(v,np.eye(6,dtype=int)) for v in parity(6)]
        parts=[]
        for t in sg:
            z=N@t
            if abs(z).sum()==10:
                U=np.vstack((np.sign(z),np.eye(6,dtype=int)[z==0])).T
                parts.append(np.kron(np.kron(U,U),t[:,None]))
    else:
        a,i,x,j=np.indices((3,6,3,6)).reshape(4,-1)
        a,x=aux[a],aux[x]
        L=parity(18)
        parts=[np.kron(signed_span(I),signed_span(J)) for I,J in rect]
    K=np.hstack(parts).T
    A,B,C,D=[g[z[:,None],z] for z in (a,i,x,j)]
    u=16*np.minimum(A,B)+np.maximum(A,B)
    v=16*np.minimum(C,D)+np.maximum(C,D)
    label=(256*np.minimum(u,v)+np.maximum(u,v)).ravel()
    labs,ind=np.unique(label,return_inverse=True)
    ind=ind.ravel()
    H=csr_matrix((np.ones(len(ind)),(ind,np.arange(len(ind)))),shape=(len(labs),len(ind)))
    ij=np.argsort(ind,kind="stable")
    groups=np.split(ij,np.cumsum(np.bincount(ind))[:-1])
    groups=[np.unravel_index(z,(len(i),len(i))) for z in groups]
    result=[]
    for LL in L:
        K1=K@LL
        _,rr,p=qr(K1.T.astype(float),mode="economic",pivoting=True)
        r=np.count_nonzero(abs(rr.diagonal())>1e-8)
        E=sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(K1[p[:r]])).to_field()
        Y=E.nullspace().to_Matrix()
        Y=sp.Matrix([[int(v*lcm(*(int(c.q) for c in row))) for v in row] for row in Y.tolist()])
        Y=Y.lll()
        B=LL@np.array(Y.T,np.int64)
        assert not (K@B).any()
        V,R=qr(B.astype(float),mode="economic")
        n=B.shape[1]
        I,J=np.triu_indices(n)
        sc=np.sqrt(1.+(I!=J))
        Af=np.empty((len(labs),len(I)))
        for p in range(n):
            sel=I==p
            outer=(V[:,p,None,None]*V[None,:,:][:,:,J[sel]]).reshape(len(ind),-1)
            Af[:,sel]=(H@outer)*sc[sel]
        Ai=np.empty((len(labs),len(I)),np.int32)
        for p,(a,b) in enumerate(groups):
            G=B[a].T@B[b]
            vals=G[I,J]*(1+(I!=J))
            assert max(abs(vals),default=0)<2**31
            Ai[p]=vals
        result.append([labs,Af,Ai,R,B,I,J,sc])
        say("block",n,"basis max",abs(B).max(),"basis condition",np.linalg.cond(R))
    return result

blocks=make(True)+make(False)
labs=np.unique(np.concatenate([b[0] for b in blocks]))
sizes=np.cumsum([0]+[len(b[-1]) for b in blocks])
F=np.zeros((len(labs),sizes[-1]),order="F")
A=np.zeros(F.shape,np.int32)
for k,b in enumerate(blocks):
    rows=np.searchsorted(labs,b[0])
    F[rows,sizes[k]:sizes[k+1]]=b[1]
    A[rows,sizes[k]:sizes[k+1]]=b[2]
    b[1]=b[2]=None
a,y=np.indices((6,6)).reshape(2,-1)
x,z=g[a[:,None],a],g[y[:,None],y]
tar=np.zeros(65536,np.int64)
np.add.at(tar,(256*np.minimum(x,z)+np.maximum(x,z)).ravel(),-np.outer(N.ravel(),N.ravel()).ravel())
tar[0]+=100
rhs=tar[labs]
assert np.count_nonzero(rhs)==np.count_nonzero(tar)

norm=np.linalg.norm(F,axis=1)
keep=norm>1e-10
assert not rhs[~keep].any()
F=F[keep]/norm[keep,None]
fr=rhs[keep]/norm[keep]
Q,R,p=qr(F.T,mode="economic",pivoting=True,check_finite=False)
rank=np.count_nonzero(abs(R.diagonal())>2e-9)
Q=np.asfortranarray(Q[:,:rank])
v0=Q@solve_triangular(R[:rank,:rank].T,fr[p[:rank]],lower=True)
assert max(abs(F@v0-fr))<1e-7
rows=np.flatnonzero(keep)[p[:rank]]
del F,R
def unpack(v,k,scaled=True):
    _,_,_,R,B,I,J,sc=blocks[k]
    X=np.empty(R.shape,dtype=v.dtype)
    q=v[sizes[k]:sizes[k+1]]
    X[I,J]=X[J,I]=q/sc if scaled else q
    return X
u=np.zeros_like(v0)
for step in range(501):
    v=v0+u-Q@(Q.T@u)
    if step%5==0 and min(eigh(unpack(v,k),eigvals_only=True,subset_by_index=(0,0))[0]
                         for k in range(4))>1e-4: break
    ref=2*v-u
    for k,(_,_,_,R,B,I,J,sc) in enumerate(blocks):
        e,V=eigh(unpack(ref,k),check_finite=False)
        u[sizes[k]:sizes[k+1]]+=(((V*np.maximum(e,2e-5))@V.T)[I,J]*sc
                                  -v[sizes[k]:sizes[k+1]])
else:
    raise ArithmeticError("no strict point")
del Q
scale=2**40
base=[]
for k,(_,_,_,R,B,I,J,sc) in enumerate(blocks):
    Z=solve_triangular(R,unpack(v,k))
    Z=solve_triangular(R,Z.T).T
    base.extend(np.rint(scale*((Z+Z.T)/2)[I,J]).astype(np.int64))
base=np.array(base)
# Split the dyadic numerators so each multiply is in range even before cancellation.
base0=base%2**20
res0=scale*rhs-(A@base0)
res1=A@(base//2**20)
assert max(abs(res1))<2**42
res=res0-2**20*res1
say("affine PSD point",step,"equations",A.shape,"rank",rank,"integer residual max",max(abs(res)))

# Choose a well-conditioned square correction system in the integer basis.
RR,pp=qr(A[rows].astype(float),mode="r",pivoting=True,check_finite=False)
cols=pp[:rank]
D=A[rows[:,None],cols].astype(np.int64)
del RR
say("selected exact minor",len(D))
def small_inv(X,p):
    n=len(X)
    T=np.c_[X%p,np.eye(n,dtype=np.int64)]
    for i in range(n):
        z=np.flatnonzero(T[i:,i])
        if not len(z): return None
        j=i+z[0]
        T[[i,j]]=T[[j,i]]
        T[i]=T[i]*pow(int(T[i,i]),-1,p)%p
        c=T[:,i].copy(); c[i]=0
        T[:,i:]=(T[:,i:]-c[:,None]*T[i,i:])%p
    return T[:,n:]
def modinv(X,p):
    n=len(X)
    U=np.c_[X%p,np.eye(n,dtype=np.int64)].astype(float)
    for j in range(0,n,64):
        h=min(64,n-j)
        panel=U[j:,j:j+h].astype(np.int64)%p
        for k in range(h):
            nz=np.flatnonzero(panel[k:,k])
            if not len(nz): return None
            m=k+nz[0]
            if m!=k:
                panel[[k,m]]=panel[[m,k]]
                U[[j+k,j+m]]=U[[j+m,j+k]]
            pivot=panel[k,k:]*pow(int(panel[k,k]),-1,p)%p
            panel[k+1:,k:]=(panel[k+1:,k:]-panel[k+1:,k,None]*pivot)%p
        inv=small_inv(U[j:j+h,j:j+h].astype(np.int64),p)
        assert inv is not None
        V=inv.astype(float)@U[j:j+h,j:]
        V-=np.rint(V/p)*p
        X1=U[:,j:]
        C=U[:,j:j+h].copy()
        X1-=C@V
        X1-=np.rint(X1/p)*p
        U[j:j+h,j:]=V
    return np.ascontiguousarray(U[:,n:])

p=65521
while True:
    U=modinv(D,p)
    if U is not None: break
    p=int(sp.prevprime(p))
say("modular inverse ready",p)
Df=D.astype(float)
b=res[rows]
assert rank*(p-1)**2<2**53 and rank*int(abs(D).max())*(p-1)<2**53
def recden(y,m):
    a,b,c,d=m,y,0,1
    bound=isqrt(m//2)
    while b>bound:
        q,r=divmod(a,b)
        a,b,c,d=b,r,d,c-q*d
    return abs(d) if abs(d)<=bound and gcd(b,d)==1 else 1
z=[0]*rank
m=1
r=b.copy()
for count in range(1,3101):
    dig=(U@(r%p)).astype(np.int64)%p
    diff=r-(Df@dig).astype(np.int64)
    assert not (diff%p).any()
    r=diff//p
    z=[a+m*int(c) for a,c in zip(z,dig)]
    m*=p
    if count%64: continue
    probes=z[:5]+[sum((i+1)*a for i,a in enumerate(z))%m]
    den=lcm(*(recden(a,m) for a in probes))
    if den.bit_length()>m.bit_length()//2+1: continue
    num=np.array([((a*den+m//2)%m)-m//2 for a in z],object)
    if max(abs(a).bit_length() for a in num)>m.bit_length()//2+8: continue
    if int(D[0].astype(object)@num)!=int(b[0])*den: continue
    if all(int(row.astype(object)@num)==int(y)*den for row,y in zip(D,b)): break
else:
    raise ArithmeticError("rational reconstruction did not finish")
say("exact correction",count,"digits; denominator bits",den.bit_length())
del U,Df,D
Ac=A[:,cols]
assert all(int(row.astype(object)@num)==int(y)*den for row,y in zip(Ac,res))
ans=base.astype(object)*den
ans[cols]+=num
denom=scale*den
# Direct integer comparison of every averaged monomial coefficient,
# independent of the dyadic residual splitting and square minor.
for row,y in zip(A,rhs):
    nz=np.flatnonzero(row)
    assert row[nz].astype(object)@ans[nz]==int(y)*denom
say("all",len(labs),"coefficient orbit sums match exactly")
margins=[]
for k in range(4):
    X=unpack(ans,k,False)
    Xf=np.array([[int(a)/denom for a in row] for row in X])
    emin=float(eigh(Xf,eigvals_only=True,subset_by_index=(0,0))[0])
    assert emin>0
    shift=2.**(floor(log2(emin))-1)
    C=np.rint(2**46*np.linalg.cholesky(Xf-shift*np.eye(len(X)))).astype(np.int64).astype(object)
    W=X*2**92-(C@C.T)*denom
    low=min(2*W[i,i]-sum(abs(y) for y in W[i]) for i in range(len(W)))
    assert low>0
    margin=0
    while low*(1<<margin)<denom*2**92: margin+=1
    margins.append(margin)
say("EXACT d=10, beta=1, bidegree (2,2); block sizes",[len(b[3]) for b in blocks],
    "certified block lower bounds 2^-k with k =",margins,
    "denominator bits",denom.bit_length(),
    "sign score histogram",np.unique(scores,return_counts=True))
```
