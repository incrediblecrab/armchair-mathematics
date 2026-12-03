```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

hs = """
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs)) == 49
n = 11
pairs = list(combinations(range(n), 2))
ii,jj = np.triu_indices(n)
d = len(ii)
fac = 1+(ii!=jj).astype(int)
ID = np.zeros((n,n),int)
ID[ii,jj] = ID[jj,ii] = np.arange(d)
i,j,k = np.array(list(combinations_with_replacement(range(n),3))).T
D = len(i)
ij,jk,ki = ID[i,j],ID[j,k],ID[k,i]
perms = np.where(i==k,1,np.where((i==j)|(j==k),3,6))
EYE = np.eye(n,dtype=np.int64)
J = np.ones(n,np.int64)
sub = np.arange(1,(1<<n)-1)
S = (sub[:,None]>>np.arange(n))&1
S2 = S[:,ii]*S[:,jj]
def prim(v):
    return v//np.maximum(1,np.gcd.reduce(abs(v),axis=-1,keepdims=True))
def mat(v):
    M=np.zeros((n,n))
    M[ii,jj]=M[jj,ii]=v/fac
    return M
def omega(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

pairid = {uv:e for e,uv in enumerate(pairs)}
jm = [[sum(1<<pairid[u,v] for u in range(v) if s>>u&1)
       for s in range(1<<v)] for v in range(n)]
labels = []
def rec(v,blocks,h):
    if v==n:
        if len(blocks)==4: labels.append(h)
        return
    if len(blocks)+n-v<4: return
    for b,s in enumerate(blocks):
        rec(v+1,blocks[:b]+[s|1<<v]+blocks[b+1:],h|jm[v][s])
    if len(blocks)<4: rec(v+1,blocks+[1<<v],h)
rec(0,[],0)
assert len(labels)==145750
bitids=np.array([pairid[int(a),int(b)] for a,b in zip(ii,jj) if a!=b],np.uint64)

def gram(A,M,w):
    W=np.maximum(mat(w),0)
    W/=max(1e-12,W.sum())
    rho=max(.001,2*np.sqrt(np.mean(W**2)))
    p=rho/(rho+2*W)
    Z=np.zeros((n,n)); U=Z.copy()
    for _ in range(65):
        t=p*(Z-U);t1=t+p-1
        T=np.where(M,t1,np.where(A,np.minimum(t,np.maximum(t1,-.5)),t))
        ev,V=np.linalg.eigh(T+U)
        Z=(V*np.maximum(ev,0))@V.T
        U+=T-Z
    q=32
    H=np.rint(q*V*np.sqrt(np.maximum(ev,0))).astype(np.int64)
    K=H@H.T
    assert max(abs(K).ravel())+q*q<1000000
    present=(K+q*q*A)**2
    R=np.where(M,present,np.maximum(present,K*K))
    return prim(16*R[ii,jj]-9*q**4)

class Cell:
    def __init__(self,h,path=()):
        h=int(h,16)
        a=[0]*n
        for e,(u,v) in enumerate(pairs):
            if h>>e&1:a[u]|=1<<v;a[v]|=1<<u
        A=self.A=np.array([[(z>>v)&1 for v in range(n)] for z in a],np.int64)
        M=self.M=np.zeros_like(A)
        w=omega(a)
        assert w[-1]==4 and not partition(w)
        for u,v in pairs:
            if A[u,v]:
                a[u]^=1<<v;a[v]^=1<<u
                M[u,v]=M[v,u]=int(partition(omega(a)))
                a[u]^=1<<v;a[v]^=1<<u
        P=[J,*EYE,*(J-4*EYE)]
        for u in range(n):
            for b,c in ((0,1),(1,8),(1,4)):
                P.append(prim(16*(c-b)**2*A[u]-9*c*c*EYE[u]-9*c*(c-2*b)*J))
        self.strong=len(P)
        P.extend(prim(sgn*(64*((s>>np.arange(n))&1)-m*J)) for s,m,sgn in path)
        self.P=np.array(P)
        self.Pscale=np.max(abs(self.P),axis=1)
        self.p=self.P/self.Pscale[:,None]
        # W^(u) is a conditional second-moment vector, times Pr(first draw=u).
        # For a true iid lift, sum_u p_u W^(u) = (p.x) packed(xx').
        self.collect=np.zeros((n*d,D))
        for u,e in ((i,jk),(j,ki),(k,ij)):
            np.add.at(self.collect,(u*d+e,np.arange(D)),1/3)
        self.collect=csr_matrix(self.collect)
        self.groups=[]
        def group(R,st,cap):
            R=np.array(R,dtype=np.int64)
            if R.ndim==1:R=R[None,:]
            keep=np.any(R!=0,axis=1)
            R=prim(R[keep])
            self.groups.append((R,R/np.max(abs(R),axis=1)[:,None],st,cap))
        u,v=np.tril_indices(len(P))
        PP=self.P[u][:,ii]*self.P[v][:,jj]+self.P[v][:,ii]*self.P[u][:,jj]
        strict=(u<self.strong)&(v<self.strong)
        group(PP[strict],True,38)
        if np.any(~strict):group(PP[~strict],False,20)
        clip=8*((J-EYE)[:,ii]*A[:,jj]+(J-EYE)[:,jj]*A[:,ii])-9
        group(clip,True,18)
        # Fractional coloring, certified by integer independent-set covers.
        inds=S[w[sub]==1]
        lp=linprog(np.ones(len(inds)),A_ub=-inds.T,b_ub=-J,bounds=(0,None),method="highs")
        assert lp.success
        b=np.rint(np.maximum(0,lp.x)*100800).astype(np.int64)
        f=Fraction(int(b.sum()),int(min(b@inds)))
        self.chi=f
        dens=16*(f.numerator-f.denominator)*A[ii,jj]-9*f.numerator
        group(dens,True,12)
        # Proper cores and Motzkin-Straus on all induced subsets.
        g=(12-12//w[sub])[:,None]
        group(g*g*S2+144*A[ii,jj]*(1-S2)-81,True,22)
        group((g-12*A[ii,jj])*S2,False,16)
        nf=np.array([(z&h).bit_count() for z in labels])
        near=np.array([z for z,c in zip(labels,nf) if c<=nf.min()+2],np.uint64)
        same=((near[:,None]>>bitids)&1).astype(np.int64)
        lab=np.zeros((len(near),d),np.int64)
        e=A[ii[ii!=jj],jj[ii!=jj]]
        lab[:,ii!=jj]=(1+4*e)*same-(1-e)
        group(lab,True,28)
        self.labels=len(lab)

    def solve(self,deadline,rounds=30):
        rows=[];st=[];seen=set()
        def add(p,Q,strong):
            r=prim(self.P[p,i]*Q[jk]+self.P[p,j]*Q[ki]+self.P[p,k]*Q[ij])
            if not np.any(r):return
            key=r.tobytes()
            if key not in seen:
                seen.add(key);rows.append(r);st.append(strong and p<self.strong)
        for g,(R,_,strict,_) in enumerate(self.groups):
            if len(R)<=n:
                for q in R:add(0,q,strict)
        G=[gram(self.A,self.M,fac/n**2)]
        add(0,G[0],True)
        prev=None
        for it in range(rounds):
            if time.monotonic()>deadline:return False,it,None,prev
            R=np.array(rows)
            m=np.max(abs(R),axis=1)
            sc=np.array([1<<(int(z)-1).bit_length() for z in m],dtype=np.int64)
            strict=np.array(st,bool)
            lp=linprog(np.r_[np.zeros(D),-1.],
                 A_ub=hstack([csr_matrix(-R/sc[:,None]),csr_matrix(strict[:,None].astype(float))],format="csr"),
                 b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(D),0]],b_eq=[1.],
                 bounds=[(0,None)]*D+[(None,None)],method="highs-ds")
            if not lp.success:
                print("LP unresolved",lp.message,flush=True)
                return False,it,None,prev
            v=lp.x[:-1];t=lp.x[-1]
            W=(self.collect@v).reshape(n,d)
            cond=self.p@W
            prev=mat(cond[0])
            if t<1.e-8:
                y=np.maximum(-lp.ineqlin.marginals,0)
                supp=np.flatnonzero(y>1.e-12)
                for scale in (44,52):
                    z=np.rint((1<<scale)*y[supp]/sc[supp]).astype(np.int64)
                    # Verify using Python integers, allowing zero coefficients
                    # since every packed cubic monomial has full-support mass.
                    c=z.astype(object)@R[supp].astype(object)
                    if max(c)<=0 and (min(c)<0 or any((z>0)&strict[supp])):
                        return True,it+1,(int(max(c)),1<<scale,len(supp),len(rows)),prev
            for Q,qf,strong,cap in self.groups:
                val=qf@cond.T
                ids=np.argpartition(val.ravel(),min(cap,val.size)-1)[:cap]
                for ix in ids:
                    u,p=divmod(int(ix),len(self.P))
                    if val[u,p] < max(t,1e-9)*1.01:
                        add(p,Q[u],strong)
            # Condition on distinct positive linear forms, not just coordinate
            # draws. Each rational square and each fixed Gram is globally valid.
            eigen=[]
            for p,c in enumerate(cond):
                ev,V=np.linalg.eigh(mat(c))
                for u in np.flatnonzero(ev < -1e-8)[:3]:
                    eigen.append((ev[u],p,V[:,u]))
            for _,p,f in sorted(eigen,key=lambda a:a[0])[:20]:
                a=np.rint(32*f).astype(np.int64)
                add(p,a[ii]*a[jj],False)
            gf=np.array([q/max(abs(q)) for q in G])
            val=gf@cond.T
            ids=np.argsort(val.ravel())[:24]
            for ix in ids:
                u,p=divmod(int(ix),len(self.P))
                if val[u,p]<max(t,1e-8):add(p,G[u],True)
            # Fit to the conditional matrices that the existing corrections
            # overestimate the most. Also fit to the unconditional moment.
            mass=cond.sum(1)
            best=np.min(val,axis=0)/np.maximum(mass,1e-7)
            eligible=np.flatnonzero((mass>0.01)&(cond.min(1)>-0.002))
            choices=[0]+list(eligible[np.argsort(-best[eligible])[:3]])
            for p in set(choices):
                q=gram(self.A,self.M,cond[p])
                if not any(np.array_equal(q,x) for x in G):G.append(q)
                add(p,q,True)
        return False,rounds,(round(float(t),9),len(rows)),prev

start=time.monotonic()
order=[0,3,6,12,17,30,31,34,40,48]+[q for q in range(49) if q not in (0,3,6,12,17,30,31,34,40,48)]
closed=[];pending=[]
for index in order:
    if time.monotonic()-start>232:break
    h=hs[index];c=Cell(h)
    ok,it,cert,w=c.solve(min(start+245,time.monotonic()+26),rounds=31)
    print("cubic root",h,"k",c.chi,"label rows",c.labels,"closed",ok,"rounds",it,
          "exact dual or numerical margin",cert,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ok:closed.append(h)
    elif w is not None:pending.append((h,w))
for h,w in pending[:2]:
    if time.monotonic()-start>250:break
    # Compare two half-cells. For a real rank-one lift subset variance is zero.
    means=S@w.sum(1);var=np.einsum("ij,ij->i",S@w,S)-means**2
    sizes=S.sum(1)
    val=var/np.minimum(sizes,n-sizes)
    val[(means<.06)|(means>.94)]=-1
    z=int(val.argmax());sm=int(sub[z]);b=int(round(64*means[z]))
    results=[]
    for sgn in (-1,1):
        if time.monotonic()-start>261:break
        ok,it,cert,_=Cell(h,[(sm,b,sgn)]).solve(start+269,rounds=26)
        results.append(ok)
        print("cubic child",h,(sm,b,sgn),ok,it,cert,flush=True)
    if results==[True,True]:closed.append(h)
print("new exact closures",len(closed)," ".join(closed),"cumulative",34+len(closed),"/83")
```
