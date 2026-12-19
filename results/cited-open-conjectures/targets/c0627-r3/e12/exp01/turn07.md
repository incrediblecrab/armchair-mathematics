```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations, product
from math import comb, gcd
from hashlib import sha256
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix

def fibres(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

def cyc(p):
    return min(p,p[1:]+p[:1],p[2:]+p[:2])

def neg(p):
    return p[0],p[2],p[1]

def canon(p,q,t):
    a,b=sorted((cyc(p),cyc(q)))
    c,d=sorted((cyc(neg(p)),cyc(neg(q))))
    return min((a,b,t),(c,d,neg(t)))

def vol(p):
    return comb(sum(p),p[1])*comb(sum(p)-p[1],p[2])

def table(cols,rows):
    n=sum(cols[0])
    out=np.empty((len(rows),len(cols),2),np.int64)
    for k,p in enumerate(cols):
        a=np.zeros((n+1,n+1),np.int64); b=np.zeros_like(a); a[0,0]=1
        for s in range(3):
            for _ in range(p[s]):
                ar=(a,-b,b-a); br=(b,a-b,-a)
                an=a.copy(); bn=b.copy()
                an[1:]+=ar[s][:-1]; bn[1:]+=br[s][:-1]
                an[:,1:]+=ar[-s][:,:-1]; bn[:,1:]+=br[-s][:,:-1]
                a,b=an,bn
        for j,(_,x,y) in enumerate(rows):
            out[j,k]=a[x,y],b[x,y]
    return out

def mul(x,y):
    a,b=x[...,0],x[...,1]; c,d=y[...,0],y[...,1]
    return np.stack((a*c-b*d,a*d+b*c-b*d),axis=-1)

def experiment(r,tag,m,budget):
    start=monotonic(); n=2*r+3; L=n+18; mass=(3**r-1)//2
    P=sorted(u for u in fibres(9) if (u[1]-u[2])%3==0)
    T=sorted(fibres(n)); D=sorted({cyc(u) for u in fibres(9)})
    ip={p:i for i,p in enumerate(P)}; it={p:i for i,p in enumerate(T)}
    di={p:i for i,p in enumerate(D)}
    ps=list(permutations(range(3)))
    images={p:[tuple(p[k] for k in s) for s in ps] for p in P+T}
    shapes=sorted({tuple(sorted(p)) for p in P})
    words=np.asarray(list(product(range(3),repeat=9)),dtype=np.int16)
    words=words[words.sum(axis=1)%3==0]
    if tag!="free":
        u=np.repeat(np.arange(3),list(map(int,tag)))
        words=words[words@u%3==0]
    wt=np.sort(np.stack([(words==i).sum(axis=1) for i in range(3)],axis=1),axis=1)
    count=np.array([np.sum(np.all(wt==p,axis=1)) for p in shapes])*3**(r-(7 if tag=="free" else 6))
    count[shapes.index((0,0,9))]-=3
    assert np.all(count%6==0)
    count//=6
    ok={s for s,c in zip(shapes,count) if c}
    prof=[(p,q,t) for i,p in enumerate(P) if tuple(sorted(p)) in ok
          for q in P[i:] if tuple(sorted(q)) in ok for t in T
          if not any((min(a,b),max(a,b),c)<(p,q,t)
                     for a,b,c in zip(images[p],images[q],images[t]))
          and max(map(sum,zip(p,q,t)))<L]
    A,B,C=np.array([(ip[p],ip[q],it[t]) for p,q,t in prof]).T
    E=table(P,D); F=table(T,T)
    rows=sorted({canon(p,q,t) for i,p in enumerate(D) for q in D[i:] for t in T
                 if (p[1]-p[2]+q[1]-q[2]+t[1]-t[2])%3==0})
    zero={canon((9-i,i,0),(9-j,j,0),(n-h,h,0))
          for K in (3,21) for i in range(10) for j in range(10)
          for h in [K-i-j] if 0<=h<=n}
    def exact(u,sel):
        p,q,t=u; i,j,k=di[p],di[q],it[t]
        z=mul(mul(E[i,A[sel]],E[j,B[sel]])+mul(E[j,A[sel]],E[i,B[sel]]),F[k,C[sel]])
        return 2*z[:,0]-z[:,1]
    vv=np.array([2*vol(p)*vol(q)*vol(t) for p,q,t in rows],np.int64)
    eq=[j for j,u in enumerate(rows) if u in zero]
    allc=np.arange(len(A))
    HH=[exact(rows[j],allc) for j in eq]; bb=[-int(vv[j]) for j in eq]
    HH.append(np.ones(len(A),np.int64)); bb.append(mass)
    for sh,c in zip(shapes,count):
        if c:
            HH.append(np.array([int(tuple(sorted(p))==sh)+int(tuple(sorted(q))==sh)
                                for p,q,_ in prof],np.int64))
            bb.append(2*int(c))
    ss=np.array([tuple(map(sum,zip(p,q,t))) for p,q,t in prof],np.int64).T
    a,b,c=ss
    HH.append(2*(a*a+b*b+c*c-a*b-b*c-c*a-L))
    bb.append(2*3**r*m-L*(L-1))
    H=np.array(HH); rhs=np.array(bb,np.int64)
    scale=np.maximum(1,np.maximum(np.max(abs(H),axis=1),abs(rhs)))
    he=H/scale[:,None]; be=rhs/scale
    active=[]; used=set(eq)
    print("rank",r,"mark pair",tag,tag,"exact doubles",m,"profiles",len(A),
          "complete rows",len(rows),"direction marginals",count.tolist(),flush=True)
    for turn in range(32):
        left=budget-(monotonic()-start)
        if left<8: break
        h=len(H); z=len(active)
        U=(np.stack([exact(rows[j],allc) for j in active])
           if active else np.empty((0,len(A)),np.int64))
        ue=U/vv[active,None] if active else U
        ae=np.column_stack((he,np.eye(h),-np.eye(h),np.zeros((h,z))))
        au=np.column_stack((-ue,np.zeros((z,2*h)),-np.eye(z))) if z else None
        lp=linprog(np.r_[np.zeros(len(A)),np.ones(2*h+z)],
                   A_eq=ae,b_eq=be,A_ub=au,b_ub=np.ones(z) if z else None,
                   bounds=(0,None),method="highs-ds",
                   options={"time_limit":min(45,left-4)})
        if not lp.success:
            print("LP stopped",lp.message,flush=True); return
        if lp.fun>1e-7:
            W=np.array([round(y*1e21/int(s)) for y,s in zip(lp.eqlin.marginals,scale)]
                       +[max(0,round(-y*1e21/int(vv[j]))) for y,j in
                         zip(lp.ineqlin.marginals,active)],dtype=object)
            J=np.vstack((H,U)); b0=np.r_[rhs,-vv[active]]
            prices=W@J.astype(object)
            left=int(W@b0.astype(object)); top=int(max(prices))
            print("exact separation lhs/max/gap",left,top,left-mass*top,
                  "active row IDs",active,"weights",W.tolist(),flush=True)
            return
        x=lp.x[:len(A)]; S=np.flatnonzero(x>1e-9)
        K=np.stack([exact(row,S) for row in rows])
        residual=1+(K/vv[:,None])@x[S]
        violated=sorted((j for j in range(len(rows)) if j not in used and residual[j]<-1e-7),
                        key=lambda j:residual[j])
        print("iteration",turn,"active",z,"support",len(S),"violations",len(violated),
              "min normalized count",round(min(residual),8),flush=True)
        if violated:
            v=violated[:20]; active+=v; used.update(v); continue
        # Recover an exact basic solution from the floating support, then
        # test every complete dual coefficient with unbounded integers.
        tight=[j for j in active if abs(residual[j])<2e-8]
        J=np.vstack((H[:,S],K[tight])); b0=np.r_[rhs,-vv[tight]]
        norms=np.maximum(1,np.max(abs(J),axis=1))
        piv=qr((J/norms[:,None]).T,pivoting=True,mode="economic")[2][:len(S)]
        mat=Matrix(J[piv].tolist()).to_DM()
        if mat.shape[0]!=mat.shape[1] or mat.det()==0:
            piv=list(Matrix(J.T.tolist()).rref()[1])
            if len(piv)!=len(S):
                print("support not basic",flush=True); return
            mat=Matrix(J[piv].tolist()).to_DM()
        num,den=mat.solve_den(Matrix(b0[piv].tolist()).to_DM())
        y=np.array([int(z) for z in num.to_Matrix()],dtype=object); den=int(den)
        if den<0: y=-y; den=-den
        g=gcd(den,*map(int,y)); den//=g; y//=g
        chk=K.astype(object)@y+vv.astype(object)*den
        assert min(y)>=0 and min(chk)>=0 and all(chk[j]==0 for j in eq)
        assert np.array_equal(H[:,S].astype(object)@y,rhs.astype(object)*den)
        serial=";".join(f"{int(j)}:{int(z)}" for j,z in zip(S,y))+"/"+str(den)
        print("EXACT RATIONAL FEASIBLE","mass",sum(y)//den,"support",len(S),
              "denominator digits",len(str(den)),"complete rows strictly positive",
              sum(z>0 for z in chk),"digest",sha256(serial.encode()).hexdigest(),
              "largest profile",prof[S[int(np.argmax(y))]],flush=True)
        return
    print("time/iteration limit",flush=True)

for args in [(6,"117",8,139),(7,"free",0,139)]:
    experiment(*args)
```
