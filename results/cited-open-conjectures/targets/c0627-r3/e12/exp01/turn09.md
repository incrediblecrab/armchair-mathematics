```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations
from math import comb, gcd
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix

def fibres(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]

def cyc(p):
    return min(p,p[1:]+p[:1],p[2:]+p[:2])

def neg(p):
    return p[0],p[2],p[1]

def canonical(p,q,t):
    a,b=sorted((cyc(p),cyc(q)))
    c,d=sorted((cyc(neg(p)),cyc(neg(q))))
    return min((a,b,t),(c,d,neg(t)))

def vol(p):
    return comb(sum(p),p[1])*comb(sum(p)-p[1],p[2])

def table(cols,rows):
    n=sum(cols[0])
    E=np.empty((len(rows),len(cols),2),np.int64)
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
            E[j,k]=a[x,y],b[x,y]
    return E

def mul(x,y):
    a,b=x[...,0],x[...,1]; c,d=y[...,0],y[...,1]
    return np.stack((a*c-b*d,a*d+b*c-b*d),axis=-1)

def run(r):
    n=2*r+3; d=(3**r-1)//2
    P=sorted(p for p in fibres(9) if (p[1]-p[2])%3==0)
    T=sorted(fibres(n)); D=sorted({cyc(p) for p in fibres(9)})
    ip={p:i for i,p in enumerate(P)}; it={p:i for i,p in enumerate(T)}
    di={p:i for i,p in enumerate(D)}
    ps=list(permutations(range(3)))
    images={p:[tuple(p[k] for k in s) for s in ps] for p in P+T}
    prof=[]; multiplicity=[]
    for i,p in enumerate(P):
        for q in P[i:]:
            for t in T:
                orbit={(a,b,c) for a,b,c in zip(images[p],images[q],images[t])}
                orbit|={(b,a,c) for a,b,c in tuple(orbit)}
                if min(orbit)!=(p,q,t): continue
                if max(map(sum,zip(p,q,t)))==18+n: continue
                prof.append((p,q,t))
                multiplicity.append(len(orbit)*vol(p)*vol(q)*vol(t))
    A,B,C=np.array([(ip[p],ip[q],it[t]) for p,q,t in prof]).T
    rows=sorted({canonical(p,q,t) for i,p in enumerate(D) for q in D[i:] for t in T
                 if (p[1]-p[2]+q[1]-q[2]+t[1]-t[2])%3==0})
    zero={canonical((9-i,i,0),(9-j,j,0),(n-h,h,0))
          for K in (3,21) for i in range(10) for j in range(10)
          for h in [K-i-j] if 0<=h<=n}
    E=table(P,D); F=table(T,T)
    def row(u,S):
        p,q,t=u; i,j,k=di[p],di[q],it[t]
        z=mul(mul(E[i,A[S]],E[j,B[S]])+mul(E[j,A[S]],E[i,B[S]]),F[k,C[S]])
        return 2*z[:,0]-z[:,1]
    V=np.array([2*vol(p)*vol(q)*vol(t) for p,q,t in rows],np.int64)
    eq=[j for j,u in enumerate(rows) if u in zero]
    allc=np.arange(len(A)); active=[]; used=set(eq)
    M=np.stack([row(rows[j],allc) for j in eq])/V[eq,None]
    for step in range(18):
        U=(np.stack([row(rows[j],allc) for j in active])/V[active,None]
           if active else None)
        lp=linprog(np.ones(len(A)),A_eq=M,b_eq=-np.ones(len(eq)),
                   A_ub=None if U is None else -U,
                   b_ub=np.ones(len(active)) if active else None,
                   bounds=(0,None),method="highs-ds",options={"time_limit":25})
        if not lp.success:
            print(r,lp.message,flush=True); return
        S=np.flatnonzero(lp.x>1e-8)
        J=np.stack([row(u,S) for u in rows])
        residual=1+(J/V[:,None])@lp.x[S]
        bad=sorted((j for j,z in enumerate(residual) if j not in used and z<-1e-8),
                   key=lambda j:residual[j])
        if bad:
            take=bad[:16]; active+=take; used.update(take); continue
        tight=eq+[j for j in active if abs(residual[j])<1e-8]
        H=J[tight]; scale=np.maximum(1,np.max(abs(H),axis=1))
        piv=qr((H/scale[:,None]).T,pivoting=True,mode="economic")[2][:len(S)]
        ids=np.asarray(tight)[piv]
        mat=Matrix(J[ids].tolist()).to_DM()
        if mat.shape[0]!=mat.shape[1] or mat.det()==0:
            piv=list(Matrix(H.T.tolist()).rref()[1])
            assert len(piv)==len(S)
            ids=np.asarray(tight)[piv]
            mat=Matrix(J[ids].tolist()).to_DM()
        num,den=mat.solve_den(Matrix((-V[ids]).tolist()).to_DM())
        y=np.array([int(a) for a in num.to_Matrix()],dtype=object); den=int(den)
        if den<0: y=-y; den=-den
        g=gcd(den,*map(int,y)); den//=g; y//=g
        Z=V.astype(object)*den+J.astype(object)@y
        assert min(y)>0 and min(Z)>=0 and all(Z[j]==0 for j in eq)
        m=Fraction(int(sum(y)),den)
        print("rank",r,"exact small-mass solution",m,"support",len(S),
              "checked complete rows",len(Z),"forced rows",len(eq),
              "implicit rational certificate: column IDs",S.tolist(),
              "square row IDs",ids.tolist(),flush=True)

        # Raise to the exact ambient rank mass without using any globally
        # constant direction. Sample a uniform evaluation word with zero
        # coordinate sum on each mark and unrestricted tail. Its Fourier
        # transform is supported on mark-constant, tail-zero dual words.
        N=3**(16+n)
        assert sum(multiplicity)==N-3
        c=Fraction(3,N)
        t=(d-m)/(1-2*c*m/(1-c))
        s=1-2*c*t/(1-c)
        assert s>0 and t>0 and s*m+t==d
        # q is the uniform law conditioned on the word not being constant.
        # For x'=s*x+t*q, the normalized dual count is exactly
        # s*(1+K*x) + (2*t/(1-c))*I[dual word in the annihilator].
        ann=[j for j,(p,q,u) in enumerate(rows) if
             max(p)==max(q)==9 and u==(n,0,0)]
        assert not set(eq).intersection(ann)
        nonzero=sum(z>0 or j in ann for j,z in enumerate(Z))
        print("EXACT full-rank relaxation FEASIBLE","mass",d,
              "positive nonconstant joint profiles",len(prof),
              "positive complete rows",nonzero,"zero rows",len(Z)-nonzero,
              "annihilator row IDs",ann,"uniform nonconstant words",N-3,
              flush=True)
        return
    print(r,"iteration limit",flush=True)

for r in (6,7):
    run(r)
```
