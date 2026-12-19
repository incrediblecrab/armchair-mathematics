```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import time
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, hstack

hs="""
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs))==49
n=11; allv=(1<<n)-1; ii,jj=np.triu_indices(n); d=len(ii)
fac=1+(ii!=jj).astype(int)
IJ=np.zeros((n,n),int)
IJ[ii,jj]=IJ[jj,ii]=np.arange(d)
I=np.eye(n,dtype=np.int64); J=np.ones(n,dtype=np.int64)
pairs=list(combinations(range(n),2))
subs=np.arange(1,allv)
S=(subs[:,None]>>np.arange(n))&1
S2=S[:,ii]*S[:,jj]
def prim(v):
    return v//max(1,int(np.gcd.reduce(abs(v).ravel())))
def mul(a,b):
    return a[ii]*b[jj]+b[ii]*a[jj]
def ome(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

# At a violating maximizer use C=D_x^(-1/2) B_+ D_x^(-1/2).
# C and C-E are PSD for the actual template adjacency E. In undoubled
# matrix coordinates let W=xx', U=W*C, V=W*C^2 (entrywise),
# H=W*E, Z=U*E. Then V1=Z1=F x. Unlike a single residual, these
# identities constrain all eleven rows simultaneously. The same PSD
# variational witness C, restricted to ANY proper support and scaled by
# any nonnegative scalar, obeys that smaller template's known bound.
class Oracle:
    def __init__(self,h):
        a=[0]*n
        for k,(i,j) in enumerate(pairs):
            if int(h,16)>>k&1:a[i]|=1<<j;a[j]|=1<<i
        self.A=A=np.array([[(v>>j)&1 for j in range(n)] for v in a],np.int64)
        w=ome(a); assert w[-1]==4 and not partition(w)
        M=A.copy()
        for i,j in pairs:
            if A[i,j]:
                a[i]^=1<<j;a[j]^=1<<i
                M[i,j]=M[j,i]=int(partition(ome(a)))
                a[i]^=1<<j;a[j]^=1<<i
        self.M=M
        self.p=12-12//w[subs]
        # All packed entries include the factor 2 off diagonal.
        # Mandatory and forbidden states are eliminated, not relaxed.
        av=A[ii,jj]; mv=M[ii,jj]; opt=np.flatnonzero(av-mv)
        cols=3*d+2*len(opt)
        self.cols=cols
        ident=np.eye(cols,dtype=np.int64)
        W,U,V=ident[:d],ident[d:2*d],ident[2*d:3*d]
        H=mv[:,None]*W; Z=mv[:,None]*U
        H[opt]=ident[3*d:3*d+len(opt)];Z[opt]=ident[3*d+len(opt):]
        self.opt=opt
        self.W,self.U,self.V,self.H,self.Z=W,U,V,H,Z
        self.mats=(W,U,U-H,V,V-Z,V-2*Z+H)
        self.signed=np.r_[np.zeros(d,bool),np.ones(d,bool),np.zeros(d+len(opt),bool),np.ones(len(opt),bool)]
        self.nz=csr_matrix(np.ones(d,dtype=np.int64)@W)
        # 2 times the row sum of the undoubled matrix.
        D=np.array([(ii==i).astype(int)+(jj==i).astype(int) for i in range(n)])
        X=D@W
        self.eq=csr_matrix(D@(V-Z))
        self.base=[];self.strict=[]
        def add(row,strict=False):
            row=prim(row)
            if np.any(row):
                self.base.append(row);self.strict.append(strict)
        for i in range(n):
            add(16*D[i]@V-9*X[i],True)
            add(4*U[IJ[i,i]]-3*W[IJ[i,i]],True)
            add(8*mul(J-I[i],A[i])@W-9*self.nz.toarray()[0],True)
        for e in opt: add(W[e]-H[e])
        # Exact squares, for either a fixed state or both allowed states.
        # V >= 2a Z+2b(U-Z)-a^2 H-b^2(W-H), by completing squares.
        for e in range(d):
            for a0,b0 in ((0,0),(1,0),(0,1),(1,1),(-1,-1)):
                add(V[e]-2*a0*Z[e]-2*b0*(U[e]-Z[e])+a0*a0*H[e]+b0*b0*(W[e]-H[e]))
        # Conditional order-two RLT on the rational tangent clip.
        P=[*I,*(J-4*I)]
        for i in range(n):
            for a0,b0 in ((0,1),(1,8),(1,4)):
                P.append(prim(16*(b0-a0)**2*A[i]-9*b0*b0*I[i]-9*b0*(b0-2*a0)*J))
        self.P=np.array(P); u,v=np.tril_indices(len(P))
        self.pol=P2=self.P[u][:,ii]*self.P[v][:,jj]+self.P[v][:,ii]*self.P[u][:,jj]
        self.pscale=np.maximum(1,abs(P2).max(1))

    def solve(self,deadline,rounds=42,path=()):
        W,U,V,H,Z=self.W,self.U,self.V,self.H,self.Z
        rows=list(self.base); strict=list(self.strict)
        def add(v,s=False):
            v=prim(v)
            if np.any(v):
                rows.append(v);strict.append(s)
        P=list(self.P)
        for mask,k,sgn in path:
            p=sgn*(64*((mask>>np.arange(n))&1)-k*J)
            for q in P+[p]:add(mul(p,q)@W)
            P.append(p)
        seen=set()
        def fresh(key,row,st=False):
            if key not in seen:
                seen.add(key);add(row,st)
        def mat(v):
            m=np.zeros((n,n));m[ii,jj]=m[jj,ii]=v/fac
            return m
        lower=np.where(self.signed,-1.,0.)
        # sum W=1, sum V=F<=1; |packed U|,|packed Z|<=1 by
        # entrywise Cauchy, and 0<=H<=W. Thus these finite boxes are exact.
        bounds=list(zip(lower,np.ones(self.cols)))+[(None,None)]
        eq=vstack([self.nz,self.eq],format="csr")
        eqt=hstack([eq,csr_matrix((eq.shape[0],1))],format="csr")
        rhs=np.r_[1.,np.zeros(n)]
        for it in range(rounds):
            if time.monotonic()>deadline:return False,it,None,None
            R=csr_matrix(np.array(rows,dtype=np.int64))
            # Dyadic row scaling permits an integer verification of the full
            # dual in one sparse matrix multiply. No rounded LP decision.
            ma=np.array([max(abs(r)) for r in rows])
            sh=np.ceil(np.log2(ma)).astype(int)
            sc=1<<sh
            # Even weak rows share the LP margin: a strictly negative
            # dual bound contradicts all rows being weakly nonnegative.
            lp=linprog(np.r_[np.zeros(self.cols),-1.],
                 A_ub=hstack([-R.multiply((1/sc)[:,None]),np.ones((len(rows),1))],format="csr"),
                 b_ub=np.zeros(len(rows)),A_eq=eqt,b_eq=rhs,bounds=bounds,method="highs-ds")
            assert lp.success,lp.message
            y=lp.x[:-1]; t=lp.x[-1]
            if t<1e-8:
                K=1<<43
                z=np.rint(K*np.maximum(0,-lp.ineqlin.marginals)/sc).astype(np.int64)
                ze=np.rint(K*lp.eqlin.marginals[1:]).astype(np.int64)
                c=np.asarray(z@R+ze@self.eq).ravel()
                assert int(abs(z)@ma)+2*int(abs(ze).sum()) < 2**62
                # Normalize the first d columns (W) by their simplex;
                # use interval bounds on all other entries.
                ub=int(max(c[:d]))+sum(abs(int(v)) if signed else max(0,int(v))
                        for v,signed in zip(c[d:],self.signed[d:]))
                if ub<0 or (ub==0 and np.any((z>0)&strict)):
                    return True,it+1,(ub,K,int(np.count_nonzero(z))),None
            w=y[:d];u=y[d:2*d];v=y[2*d:3*d]
            h=H@y;z=Z@y
            q0=self.pol@w/self.pscale
            for j in np.argsort(q0)[:28]:
                if q0[j]<max(1e-7,t):
                    fresh(("p",int(j)),self.pol[j]@W,True)
            # Separate PSD cones using only integer rank-one test vectors.
            for j,B in enumerate(self.mats):
                ev,Q=np.linalg.eigh(mat(B@y))
                for k in np.flatnonzero(ev<-1e-6)[:5]:
                    f=np.rint(48*Q[:,k]).astype(np.int64)
                    fresh(("s",j,tuple(f)),(f[ii]*f[jj])@B)
            # These additional two PSD matrices follow by congruence from
            # lambda_max(B)<=3/4 and lambda_min(B)>=-1/2. For the latter,
            # drop same-sign terms of a Rayleigh vector and apply Cauchy
            # to its two sign classes.
            x=mat(w).sum(1)
            for j,(D0,B0) in enumerate(((3,4*U),(2,4*(U-H)))):
                ev,Q=np.linalg.eigh(D0*np.diag(x)-mat(B0@y))
                for k in np.flatnonzero(ev<-1e-6)[:3]:
                    f=np.rint(32*Q[:,k]).astype(np.int64)
                    fresh(("c",j,tuple(f)),D0*(f[ii]**2+f[jj]**2)@W-2*(f[ii]*f[jj])@B0)
            for e in range(d):
                def slope(mass,moment):
                    return int(np.clip(np.rint(16*moment/max(1e-10,mass)),-96,96))
                a=slope(h[e],z[e]);b=slope(w[e]-h[e],u[e]-z[e])
                err=256*v[e]-32*(a*z[e]+b*(u[e]-z[e]))+a*a*h[e]+b*b*(w[e]-h[e])
                if err<1e-6:
                    fresh(("e",e,a,b),256*V[e]-32*(a*Z[e]+b*(U[e]-Z[e]))+
                          a*a*H[e]+b*b*(W[e]-H[e]))
            # Proper-support budget for the literal inherited PSD witness
            # c*C restricted to that support. All subtemplates of the
            # parent are covered by using the parent's induced clique cap.
            ww=S2@w; vv=S2@v; zz=S2@z
            a=np.clip(np.rint(16*zz/np.maximum(vv,1e-10)),0,96).astype(np.int64)
            val=(self.p*self.p)*ww/144+(a/16)**2*vv-(a/8)*zz
            for j in np.argsort(val)[:22]:
                if val[j]<1e-7:
                    b=int(a[j]);p=int(self.p[j]);s=S2[j]
                    fresh(("b",int(j),b),16*p*p*(s@W)+9*b*b*(s@V)-288*b*(s@Z))
            if it+1==rounds:return False,it+1,round(float(t),8),mat(w)

start=time.monotonic();done=[];un=[]
# Use the available time first on structurally different templates, then
# deeper on any root that nearly closed. Boundary supports use <=10 types.
order=[hs[i] for i in [0,3,6,12,17,30,31,34,40,48]]+[h for i,h in enumerate(hs) if i not in (0,3,6,12,17,30,31,34,40,48)]
for h in order:
    if time.monotonic()-start>242:break
    o=Oracle(h)
    ok,it,c,w=o.solve(start+253,rounds=32)
    print("root",h,"optional",len(o.opt),"closed",ok,"iters",it,"dual or numerical margin",c,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if ok:done.append(h)
    else:un.append(h)
print("new exact closures",len(done)," ".join(done))
print("root attempted without closure",len(un)," ".join(un))
print("cumulative",34+len(done),"/83")
```
