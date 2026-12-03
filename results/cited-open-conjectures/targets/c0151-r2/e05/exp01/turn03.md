```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations, combinations, product
from functools import reduce
from math import gcd, lcm
import time, shutil, hashlib, zlib, base64
import numpy as np
import scipy.linalg as la
import sympy as sp
import networkx as nx

start = time.monotonic()
gs = [g for g in nx.graph_atlas_g() if len(g)==6 and max(map(len,nx.find_cliques(g)))<=4]
P = np.array(list(permutations(range(6))))
X = np.array([nx.to_numpy_array(g,dtype=np.int8)[P[:,:,None],P[:,None,:]] for g in gs])
H = len(gs)
bad = np.array([any(g.subgraph(t).number_of_edges()==1 for t in combinations(g,3)) for g in gs])
good = np.flatnonzero(~bad)
def mask(ids):
    return sum((1<<k)*X[:,:,i,j].astype(np.int32) for k,(i,j) in enumerate(combinations(ids,2)))
def coloring(r,m):
    return next((c for c in product(range(4),repeat=r) if all((c[i]!=c[j])==bool(m>>k&1)
                for k,(i,j) in enumerate(combinations(range(r),2)))),None)
def canon(r,m):
    pairs=list(combinations(range(r),2))
    E={p for k,p in enumerate(pairs) if m>>k&1}
    return min(sum((1<<k) for k,(i,j) in enumerate(pairs) if tuple(sorted((p[i],p[j]))) in E)
               for p in permutations(range(r)))
def flag(x,r,ext):
    if not r: return sum(x[...,i,j].astype(np.int32) for i,j in combinations(ext,2))
    pats=[sum((1<<j)*x[...,j,i].astype(np.int32) for j in range(r)) for i in ext]
    if len(pats)==1: return pats[0]
    a,b=pats
    return 2*((1<<r)*np.minimum(a,b)+np.maximum(a,b))+x[...,ext[0],ext[1]]
B=[]; names=[]
dw=16*X[:,:,4,5].astype(np.int64)-9
for r,l,density in [(4,1,False),(2,2,False),(0,3,False),(2,1,True),(0,2,True)]:
    rm=mask(range(r)) if r else np.zeros((H,720),dtype=np.int32)
    e1=range(r,r+l); e2=range(r+l,r+2*l)
    f=flag(X,r,e1); h=flag(X,r,e2)
    for m in sorted(set(canon(r,int(k)) for k in np.unique(rm))):
        ok=(rm==m)
        vals=np.unique(f[ok]); s=len(vals)
        ix=np.searchsorted(vals,f)*s+np.searchsorted(vals,h)
        raw=np.array([np.bincount(j[k],weights=w[k] if density else None,minlength=s*s)
                      for j,k,w in zip(ix,ok,dw)],dtype=np.int64).reshape(H,s,s)
        V=np.eye(s,dtype=np.int64)
        c=coloring(r,m)
        if c is not None:
            v=np.zeros(s,dtype=int)
            for e in product(range(4),repeat=l):
                a=np.array(c+e)
                v[np.searchsorted(vals,flag(a[:,None]!=a[None,:],r,e1))]+=1
            j=int(np.argmax(v)); keep=np.flatnonzero(np.arange(s)!=j)
            V=V[:,keep]*v[j]; V[j,:]=-v[keep]
            for i in range(V.shape[1]): V[:,i]//=reduce(gcd,map(int,abs(V[:,i])))
        if V.shape[1]:
            B.append(V.T@raw@V); names.append((r,l,int(m),int(density)))
tab=np.array([canon(4,m) for m in range(64)])
c4=tab[mask(range(4))]
cols=[]
for m in np.unique(c4):
    ev=c4==m
    if coloring(4,int(m)) is None: cols.append((dw*ev).sum(1))
    cols.append(((3-4*X[:,:,4,5])*ev).sum(1))
for e in (0,1):
    cols.append(((16*X[:,:,0,1].astype(int)-9)*(3-4*X[:,:,2,3])*(X[:,:,4,5]==e)).sum(1))
L=np.array(cols,dtype=np.int64).T
S=np.column_stack([L,720*np.eye(H,dtype=np.int64)[:,bad]])
def ix(i,j):
    return 4*(2*X[:,:,i,4]+X[:,:,j,4])+2*X[:,:,i,5]+X[:,:,j,5]
I,J=ix(0,1),ix(2,3)
E=X[:,:,0,1]*X[:,:,2,3]
A=X[:,:,4,5].astype(np.int64)
u=np.array([0,1,-1,0])
def target(b8,c):
    v=np.array([c,1,1,-1]); N=(12-2*b8)*np.outer(u,u)+b8*np.outer(v,v)
    f=N.ravel()
    return (E*(36-(8*A+f[I])*(8*A+f[J]))).sum(1)

# Work in original symmetrized-sum units divided by 720, and whiten the
# independent equality constraints. Primal Grams are recovered below.
scales=[max(1.,np.max(abs(g))/720.) for g in B]
ss=np.maximum(1.,np.max(abs(S),axis=0)/720.)
gs0=[g/(720.*s) for g,s in zip(B,scales)]
s0=S/(720.*ss)
U,s,Vh=la.svd(np.column_stack([g.reshape(H,-1) for g in gs0]+[s0]),full_matrices=False)
rank=int(sum(s>s[0]*1e-11)); F=(U[:,:rank]/s[:rank]).T
G=[(F@g.reshape(H,-1)).reshape(rank,g.shape[1],g.shape[2]) for g in gs0]
D=F@s0
print("classes, equality classes, row rank, blocks:",H,len(good),rank,names,flush=True)
print("available standalone SDP solvers:",[x for x in ("csdp","dsdp5","sdpa") if shutil.which(x)],flush=True)

def exact(T,grams,lin):
    # Round, then correct only the multipartite rows using pivot columns.
    # The other 141 residuals need only be nonnegative.
    nc=len(lin)
    choices=[]; gc=[]
    for j,g in enumerate(B):
        for a in range(g.shape[1]):
            for b in range(a+1):
                gc.append(g[good,a,b]*(1 if a==b else 2)); choices.append((j,a,b))
    for j in range(nc):
        gc.append(L[good,j]); choices.append((-1,j,j))
    Z=np.array(gc).T
    _,R,piv=la.qr(Z.astype(float),pivoting=True,mode="economic")
    r=int(sum(abs(np.diag(R))>1e-7))
    jj=piv[:r]
    ii=la.qr(Z[:,jj].T.astype(float),pivoting=True,mode="economic")[2][:r]
    C=sp.Matrix(Z[ii][:,jj].tolist()).inv()
    def pd(M):
        a=[[int(x) for x in row] for row in M]; prev=1
        for k in range(len(a)):
            p=a[k][k]
            if p<=0: return False
            for i in range(k+1,len(a)):
                for j in range(i,len(a)):
                    t=(p*a[i][j]-a[k][i]*a[k][j])//prev
                    a[i][j]=a[j][i]=t
            prev=p
        return True
    for bits in (8,12,16,20,24,28,32,36):
        den=2**bits
        Q=[np.rint((g+g.T)*(.5*den)).astype(np.int64).astype(object) for g in grams]
        z=np.rint(lin*den).astype(np.int64).astype(object)
        def residual():
            return T.astype(object)*(den//64)-L@z-sum((g*q).sum(axis=(1,2)) for g,q in zip(B,Q))
        b=residual()[good]
        x=C*sp.Matrix(list(map(int,b[ii])))
        mult=lcm(*(int(t.q) for t in x))
        den*=mult; Q=[q*mult for q in Q]; z=z*mult
        for k,t in zip(jj,x):
            j,a,b=choices[k]; val=int(t*mult)
            if j<0: z[a]+=val
            else:
                Q[j][a,b]+=val
                if a!=b: Q[j][b,a]+=val
        R=residual()
        if any(R[good]) or min(R[bad])<=0 or min(z)<0 or not all(pd(q) for q in Q): continue
        data=[den]+list(z)+[q[i,j] for q in Q for i in range(len(q)) for j in range(i+1)]
        blob=",".join(map(str,data)).encode()
        enc=base64.b85encode(zlib.compress(blob,9)).decode()
        print("EXACT CERTIFICATE: bits, denominator, minimum bad margin, scalars, bytes, SHA256:",
              bits,den,sp.Rational(int(min(R[bad])),720*den),len(data),len(blob),hashlib.sha256(blob).hexdigest(),flush=True)
        if len(enc)<=12500: print("certificate b85:",enc,flush=True)
        return True
    return False

def fit(b8,c,mu=.002,steps=85):
    T=target(b8,c)
    b=F@(T/(64.*720)-bad/100000.)
    y=np.zeros(rank)
    for it in range(steps):
        zs=1-y@D
        mats=[np.eye(g.shape[1])-(y@g.reshape(rank,-1)).reshape(g.shape[1:]) for g in G]
        if min(zs)<=0: return False
        grad=D@(mu/zs)-b
        hess=(D*(mu/zs**2))@D.T
        invs=[]
        try:
            for g,m in zip(G,mats):
                ch=la.cholesky(m,lower=True)
                ci=la.solve_triangular(ch,np.eye(len(m)),lower=True)
                inv=ci.T@ci; invs.append(inv)
                grad+=mu*g.reshape(rank,-1)@inv.ravel()
                h=(ci@g@ci.T).reshape(rank,-1)
                hess+=mu*(h@h.T)
            dy=la.solve(hess,-grad,assume_a="pos")
        except la.LinAlgError:
            print("curvature lost",it,flush=True); break
        q=[mu*m/s for m,s in zip(invs,scales)]
        z=mu/(zs*ss)
        err=np.max(abs(sum((g*v).sum(axis=(1,2)) for g,v in zip(B,q))/720+
                          S@z/720-T/(64.*720)+bad/100000.))
        if it%10==0 or err<1e-7:
            print("fit",b8,c,"iteration",it,"max residual",float(err),"max |dual|",float(np.max(abs(y))),flush=True)
        if err<1e-7:
            ok=exact(T,q,z[:L.shape[1]])
            print("exact recovery",ok,flush=True); return ok
        if np.max(abs(y))>1e8: break
        dl=D.T@dy/zs
        ds=[dl]
        for g,m in zip(G,mats):
            inc=(dy@g.reshape(rank,-1)).reshape(g.shape[1:])
            ds.append(la.eigvalsh(inc,m))
        d=np.concatenate(ds)
        alpha=min(1.,.98/max(1e-99,max(d)))
        slope=grad@dy
        for _ in range(54):
            if -alpha*(b@dy)-mu*np.log1p(-alpha*d).sum()<=.01*alpha*slope: break
            alpha*=.5
        if alpha<1e-17: break
        y+=alpha*dy
    p=-F.T@y; p/=max(1e-30,np.max(abs(p)))
    print("approximate separating direction: target",p@T/(64*720),
          "min Gram eigenvalue",min(la.eigvalsh(np.tensordot(p,g,axes=1))[0] for g in gs0),
          "min scalar",min(p@s0),"seconds",round(time.monotonic()-start,1),flush=True)
    return False

for b8,c in [(3,1),(4,1),(2,1),(3,0),(2,2),(4,2),(6,1),(0,0)]:
    if fit(b8,c) or time.monotonic()-start>235: break
```
