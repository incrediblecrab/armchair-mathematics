```python
import time, itertools, importlib.util, hashlib, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

ids = [12608878368396,4361533902128,4387267040908,6571257690784,8210898081332,
       8210898082354,8226924787248,8228595079858,8757419824800,8757420665568,
       8757420804464,8757428082336,8757429062000,8761192459488,8761192667728,
       8774592225648,8777788285296,8787452497264,13174719855368,13174719867176,
       13174782761640,13174782765836,13176330479884,15108981586596,15382248880800,
       15382265788720,15383314234016,15388750138736,16457089147248,16487682892018,
       17035811021540,17035811402642,21425301677488,21976135456416,21977209198208,
       25260808001904,28548629723648,30192508300044,30466312362800,32656762301196]
print("Conic packages:", [s for s in ("cvxpy","clarabel","scs","cvxopt")
                         if importlib.util.find_spec(s)], flush=True)
start = time.monotonic()
n=10
pairs=list(itertools.combinations_with_replacement(range(n),2))
h=len(pairs)
d=4*h
idx=np.zeros((n,n),dtype=int)
for k,(i,j) in enumerate(pairs):
    idx[i,j]=idx[j,i]=k
unit=np.eye(n,dtype=np.int64)
U,X,V,R=[np.eye(d,dtype=np.int64)[idx+k*h] for k in range(4)]
# U=ww', V=WHW/p, R=sqrt(W) P_+ sqrt(W)/p.
w=U.sum(axis=1)
mass=w.sum(axis=0)
W=unit[:,:,None]*w[:,None,:]
cap=9*W-4*R
lo=np.repeat([0,0,-3,-3],h)
hi=np.repeat([1,1,3,3],h)
bounds=list(zip(lo,hi))
masks=np.array([[(m>>j)&1 for j in range(n)] for m in range(1024)],dtype=np.int64)
def form(M,v):
    return np.einsum("i,ijd,j->d",v,M,v,optimize=False)

def screen(g, maxround=22):
    A=np.zeros((n,n),dtype=np.int64)
    for i,j in pairs:
        if i<j:
            A[i,j]=A[j,i]=(g>>(j*(j-1)//2+i))&1
    tris=[s for s in itertools.combinations(range(n),3)
          if all(A[i,j] for i,j in itertools.combinations(s,2))]
    assert A.sum()==56 and tris and all(sum(A[i,j] for i,j in itertools.combinations(s,2))<6
                                          for s in itertools.combinations(range(n),4))
    ok=np.ones(1024,dtype=bool)
    for s in tris:
        ok &= masks[:,s].sum(1)<3
    legal=[masks[ok & (masks[:,i]==0)] for i in range(n)]
    B=np.einsum("ij,jkd->ikd",A,R)
    T=A[:,:,None]*V
    E=[]; C=[]; labels=[]; seen=set()
    def ge(row,label):
        row=np.asarray(row,dtype=np.int64)
        divisor=int(np.gcd.reduce(abs(row)))
        if not divisor:
            return
        row=-row//divisor
        key=row.tobytes()
        if key not in seen:
            C.append(row);labels.append(label);seen.add(key)
    for i in range(n):
        E.extend([X[i].sum(0)-w[i],T[i].sum(0)-w[i],A[i]@B[i]-mass])
        ge(2*V[i,i]-3*U[i,i],"diag")
        ge(2*B[i,i]-3*w[i]-3*(2*V[i,i]-3*U[i,i]),"diag")
        ge(X[i,i]-U[i,i],"diag")
        ge(9*(A[i]@U[i])-16*X[i,i],"absdiag")
    for I in masks[1:]:
        if I@A@I:
            continue
        N=(I@A>0).astype(np.int64)
        ge(9*form(U,N)-4*((I+N)@w),"t2")
        for l in range(n):
            ge(w[l]-3*(I@U[l]),"ind")
            ge(9*(N@U[l])-4*w[l]-6*(I@U[l]),"nbr")
    # Seed projected stationarity and projector-cap cones in neighborhood directions.
    for i,j in pairs:
        for sign in (-1,1):
            v=unit[i]+sign*unit[j]
            ge(form(R,v),"R");ge(form(cap,v),"cap")
            v=A[i]+sign*A[j]
            ge(form(R,v),"R");ge(form(cap,v),"cap")
        for a,b in [(i,j),(j,i)] if i!=j else [(i,j)]:
            for k in (-2,-1,1,2):
                v=A[a]+k*unit[b]
                ge(form(cap,v),"cap")
    E=np.array(E)
    b=np.zeros(len(E),dtype=int)
    def scaled(M):
        scales=np.maximum(1,abs(M).max(axis=1))
        return sparse.csr_matrix(M/scales[:,None]),scales
    EQ,se=scaled(E)
    def certificate(C):
        # Maximize total mass over homogeneous rows. The exact rounded
        # Lagrangian bounds it strictly below the required mass 1.
        UB,sc=scaled(C)
        q=linprog(-mass,A_eq=EQ,b_eq=b,A_ub=UB,b_ub=np.zeros(len(C)),
                  bounds=bounds,method="highs")
        if not q.success:
            return None
        lam=np.maximum(0,-q.ineqlin.marginals/sc)
        mu=-q.eqlin.marginals/se
        for den in (10**5,10**8,10**11,10**14):
            L=[round(float(t)*den) for t in lam]
            M=[round(float(t)*den) for t in mu]
            coeff=(-mass*den).astype(object)
            for k in np.flatnonzero(L):
                coeff += C[k].astype(object)*int(L[k])
            for k in np.flatnonzero(M):
                coeff += E[k].astype(object)*int(M[k])
            ub=-sum(int(c)*int(a if c>=0 else b) for c,a,b in zip(coeff,lo,hi))
            if ub<den:
                assert all(t>=0 for t in L)
                active=[(k,t) for k,t in enumerate(L) if t]
                rows_used=sum(labels[k]=="block" for k,t in active)
                signature=hashlib.sha256(repr((active,M,ub,den)).encode()).hexdigest()[:16]
                return (ub,den,rows_used,len(active),signature)
        return None
    for step in range(maxround+1):
        cs=np.array(C)
        UB,sc=scaled(cs)
        res=linprog(np.zeros(d),A_eq=sparse.vstack((EQ,mass[None,:])),
                    b_eq=np.r_[b,1],A_ub=UB,b_ub=np.zeros(len(C)),bounds=bounds,method="highs")
        if res.status==2:
            cert=certificate(cs)
            return ("EXACT" if cert else "uncertified",step,cert)
        if not res.success:
            return ("solver",res.message)
        if step==maxround:
            return ("open",step,np.round(w@res.x,5).tolist())
        x=res.x
        old=len(C)
        def cut(M,name,callback=None):
            m=M@x
            vals,vecs=np.linalg.eigh((m+m.T)/2)
            for k in np.flatnonzero(vals < -1e-8):
                v0=vecs[:,k]/max(abs(vecs[:,k]))
                for scale in (2,5,15,50,200,1000):
                    v=np.rint(v0*scale).astype(np.int64)
                    if v@m@v < -1e-9:
                        ge(callback(v) if callback else form(M,v),name)
                        break
        block=np.concatenate([np.concatenate([U+X-2*T,2*X-2*T],axis=1),
                              np.concatenate([2*X-2*T,2*W+4*X-2*T],axis=1)],axis=0)
        cut(block,"block")
        for MM,name in [(U,"U"),(X,"X"),(V,"V"),(R,"R"),(cap,"cap"),
                        (2*R-3*V,"rhoR"),(3*W-2*V,"rhoW")]:
            cut(MM,name)
        for i,j in pairs:
            cut(np.array([[9*U[i,j],2*V[i,j]],[2*V[i,j],X[i,j]]]),"soc")
        for i in range(n):
            for Z in (V[i],B[i],B[i]-3*V[i]):
                scores=legal[i]@(Z@x)
                j=np.argmax(scores)
                if scores[j]>A[i]@(Z@x)+1e-8:
                    ge((A[i]-legal[i][j])@Z,"rewire")
        if len(C)==old:
            return ("noseparation",step,np.round(w@res.x,5).tolist())
    raise AssertionError

unresolved=[]
for i,g in enumerate(ids):
    if time.monotonic()-start>235:
        print("not run:",ids[i:],flush=True)
        break
    ans=screen(g)
    if ans[0]!="EXACT":
        unresolved.append(g)
    print(g,ans,"elapsed",round(time.monotonic()-start,1),flush=True)
print("uncertified among attempted:",unresolved,flush=True)
```
