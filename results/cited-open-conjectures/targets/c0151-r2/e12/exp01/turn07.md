```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time, math
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

masks = """
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(masks)) == 49
n=11; full=(1<<n)-1
ii,jj=np.triu_indices(n); off=ii!=jj; fac=1+off.astype(int); d=len(ii)
pairs=list(combinations(range(n),2)); ids={p:k for k,p in enumerate(pairs)}
I=np.eye(n,dtype=np.int64); J=np.ones(n,np.int64)
subs=np.arange(1,full); S=(subs[:,None]>>np.arange(n))&1; S2=S[:,ii]*S[:,jj]
def prim(v):
    return v//np.maximum(1,np.gcd.reduce(abs(v),axis=-1,keepdims=True))
def prod(p,q):
    return p[...,ii]*q[...,jj]+p[...,jj]*q[...,ii]
def mat(v):
    W=np.empty((n,n)); W[ii,jj]=W[jj,ii]=v/fac
    return W
def omega(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

jm=[[sum(1<<ids[u,v] for u in range(v) if s>>u&1) for s in range(1<<v)]
    for v in range(n)]
labels=[]
def gen(v,blocks,h):
    if v==n:
        if len(blocks)==4: labels.append(h)
        return
    if len(blocks)+n-v<4:return
    for j,s in enumerate(blocks):
        gen(v+1,blocks[:j]+[s|1<<v]+blocks[j+1:],h|jm[v][s])
    if len(blocks)<4:gen(v+1,blocks+[1<<v],h)
gen(0,[],0)
bid=np.array([ids[int(a),int(b)] for a,b in zip(ii[off],jj[off])],np.uint64)

class Search:
    def __init__(self,h):
        self.h=h; mask=int(h,16); a=[0]*n
        for e,(i,j) in enumerate(pairs):
            if mask>>e&1:a[i]|=1<<j;a[j]|=1<<i
        self.A=A=np.array([[(v>>i)&1 for i in range(n)] for v in a],np.int64)
        self.M=M=np.zeros_like(A)
        w=omega(a); assert not partition(w) and w[-1]==4
        for i,j in pairs:
            if A[i,j]:
                a[i]^=1<<j;a[j]^=1<<i
                M[i,j]=M[j,i]=int(partition(omega(a)))
                a[i]^=1<<j;a[j]^=1<<i

        P=[J,*I,*(J-4*I)]
        for t in range(n):
            for b,c in ((0,1),(1,8),(1,4)):
                P.append(prim(16*(c-b)**2*A[t]-9*c*c*I[t]-9*c*(c-2*b)*J))
        self.P=np.array(P); u,v=np.tril_indices(len(P))
        self.groups=[]
        def group(R,strict,cap):
            R=np.atleast_2d(R)
            R=prim(R[np.any(R!=0,axis=1)])
            self.groups.append((R,R/np.max(abs(R),axis=1)[:,None],strict,cap))
        self.clip=prim(8*prod(J-I,A)-9)
        group(prod(self.P[u],self.P[v]),True,18)
        g=(12-12//w[subs])[:,None]
        group(g*g*S2+144*A[ii,jj]*(1-S2)-81,True,10)
        group((g-12*A[ii,jj])*S2,False,12)
        # Ando-Lin with an actual proper coloring, no fractional extension needed.
        def color(p,colors,remaining):
            if not remaining:return True
            u=max(remaining,key=lambda u:((sum(1<<colors[v] for v in [])),
                  len({colors[v] for v in range(n) if a[u]>>v&1 and colors[v]>=0}),
                  a[u].bit_count()))
            used={colors[v] for v in range(n) if a[u]>>v&1}
            for c in range(min(p,max(colors)+2)):
                if c not in used:
                    colors[u]=c
                    if color(p,colors,remaining-{u}):return True
                    colors[u]=-1
            return False
        p=next(p for p in range(4,12) if color(p,[-1]*n,set(range(n))))
        self.density=16*(p-1)*A[ii,jj]-9*p
        cts=[(z&mask).bit_count() for z in labels]; cutoff=min(cts)+2
        lab=np.array([z for z,c in zip(labels,cts) if c<=cutoff],np.uint64)
        same=((lab[:,None]>>bid)&1).astype(np.int64)
        L=np.zeros((len(lab),d),np.int64); av=A[ii[off],jj[off]]
        L[:,off]=(1+4*av)*same-(1-av)
        group(L,True,12)
        self.cache={};self.leaves=[];self.nodes=0;self.its=0;self.signzero=0
        self.minmargin=None
        self.gram(np.ones((n,n))/n**2,90)

    def store(self,r,st):
        r=prim(np.asarray(r,dtype=np.int64))
        if not np.any(r):return
        self.cache[r.tobytes()]=(r,st)

    def gram(self,W,steps=32):
        A=self.A; M=self.M
        rho=max(.001,2*np.sqrt(np.mean(W**2)))
        q0=rho/(rho+2*np.maximum(W,0))
        U=np.zeros((n,n));Z=U.copy()
        for _ in range(steps):
            z=q0*(Z-U); z1=z+q0-1
            T=np.where(M,z1,np.where(A,np.minimum(z,np.maximum(z1,-.5)),z))
            ev,V=np.linalg.eigh(T+U)
            Z=(V*np.maximum(ev,0))@V.T
            U+=T-Z
        q=64
        H=np.rint(q*V*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        K=H@H.T; assert np.max(abs(K))+q*q<1000000
        present=(K+q*q*A)**2
        self.store(16*np.where(M,present,np.maximum(present,K*K))[ii,jj]-9*q**4,True)

    def copos(self,W):
        # For any z>=0, weighted Motzkin-Straus on the support of z gives
        # (g_s-A) : diag(z) W diag(z) >= 0 for actual W=xx'.
        # Search nonbinary z starting at all singleton seeds and several
        # eigenvectors, then check only integer vectors in the certificate.
        B=(3-4*self.A)*W
        ev,U=np.linalg.eigh(B)
        Z=np.vstack((I, np.maximum(U.T,0), np.maximum(-U.T,0),J))
        norm=1e-14+np.max(np.sum(abs(B),axis=1))
        for _ in range(16):
            Z=np.maximum(0,Z-(Z@B)/norm)
            Z/=np.maximum(1e-12,np.linalg.norm(Z,axis=1))[:,None]
        vals=np.sum((Z@B)*Z,axis=1)
        for t in np.argsort(vals)[:3]:
            if vals[t]<-1e-7:
                z=np.rint(48*Z[t]).astype(np.int64)
                self.store((3-4*self.A[ii,jj])*z[ii]*z[jj],False)

    def cell(self,path,inherit):
        self.nodes+=1
        P=list(self.P); branch=[]
        for p in path:
            branch.extend(prim(prod(p,np.array(P+[p]))));P.append(p)
        groups=list(self.groups)
        if branch:
            B=np.array(branch)
            groups.append((B,B/np.maximum(1,np.max(abs(B),axis=1))[:,None],False,22))
        active=dict(inherit)
        def add(r,st):
            if np.any(r):active[r.tobytes()]=(r,st)
        for r in self.clip:add(r,True)
        add(self.density,True)
        for r,st in list(self.cache.values())[:3]:add(r,st)
        limit=26 if not path else (16 if len(path)<3 else 12)
        for it in range(limit):
            self.its+=1
            R=np.array([r for r,s in active.values()])
            strong=np.array([s for r,s in active.values()])
            sc=np.max(abs(R),axis=1)
            lp=linprog(np.r_[np.zeros(d),-1.],A_ub=np.c_[-R/sc[:,None],np.ones(len(R))],
                b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(d),0]],b_eq=[1.],
                bounds=[(0,None)]*d+[(None,None)],method="highs-ds")
            assert lp.success,lp.message
            v=lp.x[:-1]; t=lp.x[-1]; W=mat(v)
            y=np.maximum(0,-lp.ineqlin.marginals)
            if t<1e-8:
                supp=np.flatnonzero(y>1e-13)
                # Independent integer verification; the scaled LP margin
                # is never accepted as a proof of anything.
                for power in (44,52):
                    z=np.rint((1<<power)*y[supp]/sc[supp]).astype(np.int64)
                    c=z.astype(object)@R[supp].astype(object)
                    hi=int(max(c))
                    if hi<=0 and (min(c)<0 or any((z>0)&strong[supp])):
                        self.signzero+=hi==0
                        self.leaves.append((len(path),len(supp)))
                        frac=Fraction(hi,1<<power)
                        self.minmargin=frac if self.minmargin is None else max(self.minmargin,frac)
                        return True,None,None
            if it+1==limit:break
            old=len(active)
            for Q,F,st,cap in groups:
                val=F@v
                ids0=np.argpartition(val,min(cap,len(val))-1)[:cap]
                for u in ids0:
                    if val[u]<t+1e-8:add(Q[u],st)
            ev,U=np.linalg.eigh(W)
            for u in np.flatnonzero(ev<-2e-6)[:4]:
                z=np.rint(32*U[:,u]).astype(np.int64)
                self.store(z[ii]*z[jj],False)
            self.copos(W); self.gram(W)
            # Other cells' globally valid cuts are available, but only
            # add separated rows. Local inherited cuts stay on their path.
            if len(self.cache):
                items=list(self.cache.values()); C=np.array([r for r,st in items])
                scores=(C@v)/np.max(abs(C),axis=1)
                ix=np.argpartition(scores,min(12,len(scores))-1)[:12]
                for u in ix:
                    if scores[u]<t+1e-8:add(*items[u])
            if len(active)==old:break
        # Preserve the parent's dual-active constraints. Restarting each
        # child from the bare root repeatedly rediscovers these same rows.
        items=list(active.items())[:len(R)]
        keep={key:val for (key,val),yy,sl in zip(items,y,lp.ineqlin.residual)
              if yy>1e-9 or sl<1e-8}
        return False,W,keep

    def tree(self,deadline,cap=1001):
        stack=[((),{})]
        while stack and self.nodes<cap and time.monotonic()<deadline:
            path,inherit=stack.pop()
            ok,W,retain=self.cell(path,inherit)
            if ok:continue
            x=W.sum(1);mu=S@x
            var=np.sum((S@W)*S,axis=1)-mu**2
            sz=S.sum(1)
            lo=np.maximum(0,64-16*(n-sz));hi=np.minimum(64,16*sz)
            for p in path:
                p0=int(p.min()); p1=int(p.max())
                if p1-p0!=64:continue
                mask=sum(1<<v for v in range(n) if p[v]==p1)
                lo[subs==mask]=np.maximum(lo[subs==mask],-p0)
                hi[subs==(full^mask)]=np.minimum(hi[subs==(full^mask)],64+p0)
            b=np.clip(np.rint(64*mu).astype(int),lo+1,hi-1)
            score=(np.maximum(var,0)+.0001*((hi-lo)/64)**2)/(sz*(n-sz)/n)
            score[hi-lo<2]=-1
            ix=int(np.argmax(score));assert score[ix]>=0
            p=64*S[ix]-b[ix]*J
            stack.extend([(path+(p,),retain),(path+(-p,),retain)])
        return len(stack)

start=time.monotonic();done=[];incomplete=[]
# Finish full trees rather than capping every template just before closure.
for h in masks:
    if time.monotonic()-start>235:break
    z=Search(h)
    pending=z.tree(min(start+259,time.monotonic()+70))
    print("tree",h,"nodes",z.nodes,"verified leaves",len(z.leaves),"pending",pending,
          "rounds",z.its,"max leaf depth",max((a for a,b in z.leaves),default=None),
          "weakest verified integer-dual upper margin",z.minmargin,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    (incomplete if pending else done).append(h)
print("new exact closures",len(done)," ".join(done))
print("cumulative",34+len(done),"/83; remaining", " ".join(h for h in masks if h not in done))
```
