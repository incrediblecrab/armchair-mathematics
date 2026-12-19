```python
import itertools, math, time, hashlib
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

ids = [8757419824800,8761192667728,8777788285296,13174719855368,13174782761640,
       15382248880800,15382265788720,15383314234016,15388750138736,16457089147248,
       16487682892018,17035811021540,17035811402642,21976135456416,21977209198208,
       25260808001904,28548629723648,30466312362800,32656762301196,12608878368396]
start=time.monotonic()
n=10
pairs=list(itertools.combinations_with_replacement(range(n),2))
h=len(pairs); d=4*h
idx=np.zeros((n,n),dtype=int)
for k,(i,j) in enumerate(pairs):
    idx[i,j]=idx[j,i]=k
U,X,V,R=[np.eye(d,dtype=np.int64)[idx+k*h] for k in range(4)]
e=np.eye(n,dtype=np.int64)
w=U.sum(1); mass=w.sum(0); W=e[:,:,None]*w[:,None]
cap=9*W-4*R
lo=np.repeat([0,0,-3,-3],h); hi=np.repeat([1,1,3,3],h)
bounds=list(zip(lo,hi))
masks=np.array([[(m>>j)&1 for j in range(n)] for m in range(1024)],dtype=np.int64)
def form(M,v):
    return np.einsum("i,ijd,j->d",v,M,v)
def run(g):
    A=np.zeros((n,n),dtype=np.int64)
    for i,j in pairs:
        if i!=j:
            A[i,j]=A[j,i]=(g>>(j*(j-1)//2+i))&1
    assert A.sum()==56
    nb=[sum(int(v)<<j for j,v in enumerate(row)) for row in A]
    ind=[m for m in range(1024) if not any((m>>i)&1 and m&nb[i] for i in range(n))]
    two={a|b for a in ind for b in ind}
    three={a|b for a in two for b in ind}
    assert 1023 not in three and any((1023^a) in three for a in ind)
    tris=[s for s in itertools.combinations(range(n),3)
          if all(A[i,j] for i,j in itertools.combinations(s,2))]
    assert tris and not any(all(A[i,j] for i,j in itertools.combinations(s,2))
                            for s in itertools.combinations(range(n),4))
    valid=np.ones(1024,dtype=bool)
    for s in tris: valid &= masks[:,s].sum(1)<3
    legal=[masks[valid & (masks[:,i]==0)] for i in range(n)]
    B=np.einsum("ij,jkd->ikd",A,R)
    AU=A[:,:,None]*U; T=A[:,:,None]*V
    block=np.block([[np.zeros((1,1))]]) if False else np.concatenate((
        np.concatenate((U+X-2*T,2*X-2*T),axis=1),
        np.concatenate((2*X-2*T,2*W+4*X-2*T),axis=1)),axis=0)
    # S_- >= 0 and S_- <= (2/3)(I-P_+); 4/9 <= p <= (3/4)(2/3)=1/2.
    neg=V-2*AU
    # V-2*AU need not be PSD when p<1/2 by direct subtraction of AU;
    # instead V-2*AU = 2*(p*V-AU)+(1-2*p)*V, both PSD.
    negcap=18*W+27*AU-12*V-8*R
    assert all(v in ind for v in [0])
    E=[]; rows=[]; names=[]; seen=set()
    def ge(row,name):
        div=int(np.gcd.reduce(abs(row)))
        if div:
            row=-row//div
            b=row.tobytes()
            if b not in seen:
                seen.add(b); rows.append(row); names.append(name)
    for i in range(n):
        E.extend([X[i].sum(0)-w[i],T[i].sum(0)-w[i],A[i]@B[i]-mass])
        ge(2*V[i,i]-3*U[i,i],"diag")
        ge(2*B[i,i]-3*w[i]-3*(2*V[i,i]-3*U[i,i]),"diag")
        ge(X[i,i]-U[i,i],"diag")
        ge(9*(A[i]@U[i])-16*X[i,i],"abs")
        for N in legal[i]:
            delta=A[i]-N
            if 1<=np.count_nonzero(delta)<=2:
                for Z in (V[i],B[i],B[i]-3*V[i]):
                    ge(delta@Z,"rewire")
    for m in ind[1:]:
        I=masks[m]; N=(I@A>0).astype(np.int64)
        ge(9*form(U,N)-4*((I+N)@w),"nbr2")
        for l in range(n):
            ge(w[l]-3*(I@U[l]),"ind")
            ge(9*(N@U[l])-4*w[l]-6*(I@U[l]),"nbr")
    # Only use inclusion-maximal colorable subsets. These are familiar
    # interlacing cuts: p <= tr(S^2) - tr(S_F^2)/k for k-colorable F.
    density=AU.sum(axis=(0,1))
    ge(27*density-16*mass,"4color")
    for k,S in [(2,two),(3,three)]:
        for m in sorted(S):
            if all((m|(1<<i)) not in S for i in range(n) if not (m>>i)&1):
                ge(9*k*density-9*form(AU,masks[m])-4*k*mass,"deletion")
    for i,j in pairs:
        for a,b in [(1,-2),(1,-3),(1,-4),(2,-5),(2,-7),(1,3)]:
            ge(9*a*a*U[i,j]+4*a*b*V[i,j]+b*b*X[i,j],"soc")
        for sign in (-1,1):
            for v in (e[i]+sign*e[j],A[i]+sign*A[j]):
                for M,name in [(R,"R"),(cap,"cap"),(neg,"neg"),(negcap,"negcap")]:
                    ge(form(M,v),name)
        for a,b in ((i,j),(j,i)):
            for k in (-2,-1,1,2):
                ge(form(cap,A[a]+k*e[b]),"cap")
    E=np.array(E)
    Cbase=len(rows)
    def scaled(mat):
        sc=np.maximum(1,abs(mat).max(axis=1))
        return sparse.csr_matrix(mat/sc[:,None]),sc
    EQ,se=scaled(E); b=np.zeros(len(E))
    eq1=sparse.vstack((EQ,mass[None,:]),format="csr")
    for step in range(46):
        cs=np.array(rows)
        C,sc=scaled(cs); zeros=np.zeros(len(rows))
        opt=linprog(np.zeros(d),A_eq=eq1,b_eq=np.r_[b,1],A_ub=C,b_ub=zeros,
                    bounds=bounds,method="highs")
        if opt.status==2:
            q=linprog(-mass,A_eq=EQ,b_eq=b,A_ub=C,b_ub=zeros,bounds=bounds,method="highs")
            if not q.success: return ("no dual",q.message)
            lam=np.maximum(0,-q.ineqlin.marginals/sc)
            mu=-q.eqlin.marginals/se
            for den in [10**5,10**8,10**11,10**14]:
                L=[round(float(t)*den) for t in lam]
                M=[round(float(t)*den) for t in mu]
                co=(-mass*den).astype(object)
                for k in np.flatnonzero(L): co+=cs[k].astype(object)*L[k]
                for k in np.flatnonzero(M): co+=E[k].astype(object)*M[k]
                ub=-sum(int(c)*int(a if c>=0 else b) for c,a,b in zip(co,lo,hi))
                if ub<den:
                    active=[k for k in range(len(L)) if L[k]]
                    assert all(L[k]>0 for k in active)
                    witness=hashlib.sha256()
                    for k in active:
                        witness.update(f"{L[k]}:".encode()+cs[k].astype("<i8").tobytes())
                    for k,t in enumerate(M):
                        if t: witness.update(f"{t}:".encode()+E[k].astype("<i8").tobytes())
                    return ("EXACT",step,ub,den,len(active),
                            sum(names[k]=="block" for k in active),
                            sum(name=="block" for name in names),witness.hexdigest()[:16])
            return ("failed rounding",step)
        if not opt.success:return ("solver",opt.message)
        x=opt.x; old=len(rows)
        def cut(M,name):
            m=M@x
            vals,vecs=np.linalg.eigh((m+m.T)/2)
            for k in np.flatnonzero(vals < -1e-8):
                v0=vecs[:,k]/max(abs(vecs[:,k]))
                for scale in (2,5,15,50,200,1000):
                    v=np.rint(v0*scale).astype(np.int64)
                    if v@m@v < -1e-9:
                        ge(form(M,v),name)
                        break
        for mat,name in [(block,"block"),(R,"R"),(cap,"cap"),(U,"U"),(X,"X"),
                         (V,"V"),(neg,"neg"),(negcap,"negcap"),
                         (2*R-3*V,"rhoR"),(3*W-2*V,"rhoW")]:
            cut(mat,name)
        for i,j in pairs:
            cut(np.array([[9*U[i,j],2*V[i,j]],[2*V[i,j],X[i,j]]]),"soc")
        for i in range(n):
            for Z in (B[i],V[i],B[i]-3*V[i]):
                scores=legal[i]@(Z@x); best=np.argmax(scores)
                if scores[best]>A[i]@(Z@x)+1e-8:
                    ge((A[i]-legal[i][best])@Z,"rewire")
        if len(rows)==old: break
    ww=w@x
    bint=np.maximum(1,np.rint(1000*ww)).astype(int)
    return ("not excluded",step,bint.tolist(),Cbase,len(rows))
for j,g in enumerate(ids):
    if time.monotonic()-start>232:
        print("not run",ids[j:],flush=True);break
    print(g,run(g),"seconds",round(time.monotonic()-start,1),flush=True)
```
