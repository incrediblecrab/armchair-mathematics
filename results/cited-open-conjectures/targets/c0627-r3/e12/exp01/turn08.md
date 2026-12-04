```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import combinations_with_replacement, permutations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def fibres(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

shapes=sorted({tuple(sorted(p)) for p in fibres(9) if (p[1]-p[2])%3==0})
ps=list(permutations(range(3)))

def all_marks():
    # Choose an indexed affine basis 0,e1,...,ea of one zero nine.
    # Of the remaining 8-a terms the last is forced by the sum.
    # A triple-free nine has at least five sites, so cannot fit in a
    # ternary affine plane (a cap there has at most four sites).
    ans={}
    for a in range(3,8):
        Q=3**a; pw=3**np.arange(a)
        g=(np.arange(Q)[:,None]//pw%3).astype(np.int16)
        basis=[0]+pw.tolist()
        neg=((-g%3)@pw).astype(np.int16)
        dirs=np.flatnonzero(np.arange(Q)<neg)
        ev=(g@g[dirs].T%3).astype(np.int8)
        f0=(ev[basis]==0).sum(axis=0).astype(np.int8)
        f1=(ev[basis]==1).sum(axis=0).astype(np.int8)
        lut=np.full((10,10),-1,np.int8)
        for h,s in enumerate(shapes):
            for x,y,z in set(permutations(s)): lut[x,y]=h
        seen=set(); tried=0; good=0
        triples=np.array([(i,j,k) for k in range(9) for j in range(k)
                           for i in range(j)]).T
        from itertools import islice
        it=combinations_with_replacement(range(Q),7-a)
        while True:
            batch=list(islice(it,400))
            if not batch: break
            tried+=len(batch)
            b=np.array(batch,int).reshape(len(batch),7-a)
            last=((-1-g[b].sum(axis=1))%3)@pw
            v=np.column_stack((np.broadcast_to(basis,(len(b),len(basis))),b,last))
            i,j,k=triples
            # Vector group sums cannot be computed by adding encoded labels.
            ok=np.ones(len(v),bool)
            for ii,jj,kk in zip(i,j,k):
                ok &= np.any((g[v[:,ii]]+g[v[:,jj]]+g[v[:,kk]])%3!=0,axis=1)
            tail=v[ok,len(basis):]
            good+=len(tail)
            if not len(tail): continue
            e=ev[tail]
            f=f0+(e==0).sum(axis=1); h=f1+(e==1).sum(axis=1)
            ids=lut[f,h]
            assert ids.min()>=0
            counts=np.stack([(ids==j).sum(axis=1) for j in range(len(shapes))],axis=1)
            seen.update(map(tuple,counts.tolist()))
        ans[a]=sorted(seen)
        print("mark affine rank",a,"basis completions",tried,"triple-free",good,
              "distinct directional marginals",len(seen),flush=True)
    return ans

def cyc(u): return min(u,u[1:]+u[:1],u[2:]+u[:2])
def neg(u): return u[0],u[2],u[1]
def canon(p,q,t):
    a,b=sorted((cyc(p),cyc(q)))
    c,d=sorted((cyc(neg(p)),cyc(neg(q))))
    return min((a,b,t),(c,d,neg(t)))
def vol(p): return comb(sum(p),p[1])*comb(sum(p)-p[1],p[2])

def table(cols,rows):
    n=sum(cols[0]); out=np.empty((len(rows),len(cols),2),np.int64)
    for k,p in enumerate(cols):
        a=np.zeros((n+1,n+1),np.int64); b=np.zeros_like(a); a[0,0]=1
        for s in range(3):
            for _ in range(p[s]):
                ar=(a,-b,b-a); br=(b,a-b,-a)
                an=a.copy(); bn=b.copy()
                an[1:]+=ar[s][:-1]; bn[1:]+=br[s][:-1]
                an[:,1:]+=ar[-s][:,:-1]; bn[:,1:]+=br[-s][:,:-1]
                a,b=an,bn
        for j,(_,x,y) in enumerate(rows): out[j,k]=a[x,y],b[x,y]
    return out

def mul(x,y):
    a,b=x[...,0],x[...,1]; c,d=y[...,0],y[...,1]
    return np.stack((a*c-b*d,a*d+b*c-b*d),axis=-1)

def run(r,marks,budget):
    start=monotonic(); n=2*r+3; L=n+18; mass=(3**r-1)//2
    P=sorted(u for u in fibres(9) if (u[1]-u[2])%3==0)
    T=sorted(fibres(n)); D=sorted({cyc(u) for u in fibres(9)})
    ip={u:i for i,u in enumerate(P)}; it={u:i for i,u in enumerate(T)}
    di={u:i for i,u in enumerate(D)}
    imgs={u:[tuple(u[i] for i in s) for s in ps] for u in P+T}
    prof=[(p,q,t) for i,p in enumerate(P) for q in P[i:] for t in T
          if not any((min(a,b),max(a,b),c)<(p,q,t)
                     for a,b,c in zip(imgs[p],imgs[q],imgs[t]))]
    A,B,C=np.array([(ip[p],ip[q],it[t]) for p,q,t in prof]).T
    E=table(P,D); F=table(T,T)
    rows=sorted({canon(p,q,t) for i,p in enumerate(D) for q in D[i:] for t in T
                 if (p[1]-p[2]+q[1]-q[2]+t[1]-t[2])%3==0})
    zero={canon((9-i,i,0),(9-j,j,0),(n-h,h,0))
          for K in (3,21) for i in range(10) for j in range(10)
          for h in [K-i-j] if 0<=h<=n}
    def exact(u,S):
        p,q,t=u; i,j,k=di[p],di[q],it[t]
        z=mul(mul(E[i,A[S]],E[j,B[S]])+mul(E[j,A[S]],E[i,B[S]]),F[k,C[S]])
        return 2*z[:,0]-z[:,1]
    vv=np.array([2*vol(p)*vol(q)*vol(t) for p,q,t in rows],np.int64)
    eq=[j for j,u in enumerate(rows) if u in zero]
    allc=np.arange(len(A))
    HH=[exact(rows[j],allc) for j in eq]; bb=[-int(vv[j]) for j in eq]
    HH.append(np.ones(len(A),np.int64)); bb.append(mass)
    tots=np.array([tuple(map(sum,zip(p,q,t))) for p,q,t in prof],np.int64)
    a,b,c=tots.T
    HH.append(2*(a*a+b*b+c*c-a*b-b*c-c*a-L)); bb.append(-L*(L-1))
    first=len(HH)
    for sh in shapes:
        HH.append(np.array([int(tuple(sorted(p))==sh)+int(tuple(sorted(q))==sh)
                            for p,q,_ in prof],np.int64)); bb.append(0)
    HH.append(np.zeros(len(A),np.int64)); bb.append(2)
    H=np.array(HH); rhs=np.array(bb,np.int64); nr=len(H)
    tags=[]; marg=[]
    for ar in marks:
        if ar>r: continue
        lift=3**(r-ar)
        for i,v in enumerate(marks[ar]):
            w=np.array(v)*lift; w[0]+=(lift-1)//2
            assert sum(w)==mass
            tags.append((ar,i)); marg.append(w)
    Y=np.zeros((nr,len(tags)),np.int64)
    Y[first:-1]=-np.array(marg).T; Y[-1]=1
    mcol=np.zeros(nr,np.int64); mcol[first-1]=-2*3**r
    mc=L//2
    print("rank",r,"unrestricted columns",len(A),"mark types",len(tags),
          "full complete rows",len(rows),flush=True)
    # First allow every type and every cut. If this survives, restrict
    # both marks to have the largest possible affine rank.
    for minrank,cut in [(3,0),(r,3)]:
        active=[]; used=set(eq)
        S0=np.flatnonzero(L-tots.max(axis=1)>=cut)
        Z=np.array([j for j,(ar,_) in enumerate(tags) if ar>=minrank])
        J=np.column_stack((H[:,S0],Y[:,Z],mcol))
        scale=np.maximum(1,np.maximum(np.max(abs(J),axis=1),abs(rhs)))
        ne=len(S0); ny=len(Z)
        for step in range(18):
            left=budget-(monotonic()-start)
            if left<5: return
            z=len(active)
            U=np.stack([exact(rows[j],S0) for j in active]) if z else np.empty((0,ne),np.int64)
            ae=np.column_stack((J/scale[:,None],np.eye(nr),-np.eye(nr),np.zeros((nr,z))))
            au=(np.column_stack((-U/vv[active,None],np.zeros((z,ny+1+2*nr)),-np.eye(z)))
                if z else None)
            lp=linprog(np.r_[np.zeros(ne+ny+1),np.ones(2*nr+z)],
                       A_eq=ae,b_eq=rhs/scale,A_ub=au,b_ub=np.ones(z) if z else None,
                       bounds=[(0,None)]*(ne+ny)+[(0,mc)]+[(0,None)]*(2*nr+z),
                       method="highs-ds",options={"time_limit":min(38.,left-2)})
            if not lp.success:
                print("LP stopped",lp.message,flush=True); break
            if lp.fun>1e-7:
                w=np.array([round(float(y)*1e21/int(s)) for y,s in zip(lp.eqlin.marginals,scale)],
                           dtype=object)
                u=np.array([max(0,round(-float(y)*1e21/int(vv[j]))) for y,j in
                            zip(lp.ineqlin.marginals,active)],dtype=object)
                prices=w@H[:,S0].astype(object)+u@U.astype(object)
                cx=int(max(prices)); cy=int(max(w@Y[:,Z].astype(object)))
                cm=max(0,int(w@mcol.astype(object)))
                lhs=int(w@rhs.astype(object)-u@vv[active].astype(object))
                gap=lhs-mass*cx-2*cy-mc*cm
                print("min rank/cut",minrank,cut,"integer lhs/column caps/gap",
                      lhs,cx,cy,cm,gap,flush=True)
                if gap>0:
                    print("exact multipliers",w.tolist(),"positive complete rows",
                          [(j,int(v)) for j,v in zip(active,u) if v],flush=True)
                if gap>0 and minrank==3 and cut==0: return
                break
            x=lp.x[:ne]; si=np.flatnonzero(x>1e-9); S=S0[si]
            K=np.stack([exact(row,S) for row in rows])
            sl=1+(K/vv[:,None])@x[si]
            bad=sorted((j for j in range(len(rows)) if j not in used and sl[j]<-1e-7),
                       key=lambda j:sl[j])
            print("min rank/cut",minrank,cut,"iteration",step,"support",len(si),
                  "violated",len(bad),"doubles",round(lp.x[ne+ny],5),flush=True)
            if not bad:
                print("numerical survivor mark mixture",
                      [(tags[j],round(w,5)) for j,w in zip(Z,lp.x[ne:ne+ny]) if w>1e-8],
                      "full normalization and all nonnegative rows",flush=True)
                break
            take=bad[:25]; active.extend(take); used.update(take)

marks=all_marks()
for rank in (6,7): run(rank,marks,125)
```
