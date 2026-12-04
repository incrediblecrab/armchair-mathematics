```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from itertools import product
from math import comb
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def parts(k,m):
    if m==1:
        yield (k,)
    else:
        for i in range(k+1):
            for t in parts(k-i,m-1):
                yield (i,)+t

def tr(t):
    return tuple(t[3*i+j] for j in range(3) for i in range(3))

class Pairs:
    def __init__(self,n,M):
        self.M=M; self.n=n; self.s={b:(b,7-b,n-7) for b in M}
        self.orbs=[]
        for r,c in product(M,repeat=2):
            if r>c:continue
            for p in parts(c,3):
                for q in parts(7-c,3):
                    a=tuple(s-i-j for s,i,j in zip(self.s[r],p,q))
                    if min(a)<0:continue
                    t=tuple(z for row in zip(p,q,a) for z in row)
                    diag=not any(t[i] for i in (1,2,3,5,6,7))
                    if not(t[1]+t[3] or diag):continue
                    key=(r,c,t); rev=(c,r,tr(t))
                    if rev<key:continue
                    self.orbs.append([key] if key==rev else [key,rev])
        O=self.orbs
        self.mx=[M[r]*M[c] for ((r,c,t),*_) in O]
        self.rows=[]
        def eq(row,z):
            self.rows.extend([(row,z),([-x for x in row],-z)])
        for r,c in product(M,repeat=2):
            if r<=c:eq([sum(a==r and b==c for a,b,t in o) for o in O],M[r]*M[c])
        for r in M:
            eq([int(a==r and b==r and not any(t[j] for j in (1,2,3,5,6,7)))
                for ((a,b,t),*_) in O],M[r])
            for k in product(*(range(s+1) for s in self.s[r])):
                row=[sum(C(t[2],k[0]-t[0])*C(t[5],k[1]-t[3])*C(t[8],k[2]-t[6])
                         for a,b,t in o if a==r) for o in O]
                if max(row):
                    self.rows.append((row,M[r]*C(r,k[0])*C(7-r,k[1])*C(n-7,k[2])))

    def flags(self,u,v):
        D=C(self.n,u)*C(self.n-u,v)
        U=np.array(list(parts(u,9)),dtype=np.int16)
        V=np.array(list(parts(v,9)),dtype=np.int16)
        P=np.repeat(U,len(V),axis=0); Q=np.tile(V,(len(U),1))
        def cod(p,q):
            return ((p[...,0]*(u+1)+p[...,1])*(v+1)+q[...,0])*(v+1)+q[...,1]
        def ids(axis):
            return cod(P.reshape(-1,3,3).sum(axis),Q.reshape(-1,3,3).sum(axis))
        ii,jj=ids(2),ids(1)
        lookup={};block={};marg=[]
        for r in self.M:
            lo=len(marg); lookup[r]=np.full((u+1)**2*(v+1)**2,-1)
            for p in parts(u,3):
                for q in parts(v,3):
                    cnt=C(self.s[r][0],p[0])*C(self.s[r][0]-p[0],q[0])
                    for j in (1,2):cnt*=C(self.s[r][j],p[j])*C(self.s[r][j]-p[j],q[j])
                    if cnt:
                        lookup[r][cod(np.array(p),np.array(q))]=len(marg)-lo
                        marg.append(cnt)
            assert sum(marg[lo:])==D
            block[r]=slice(lo,len(marg))
        mult=np.array([[[C(s,i)*C(s-i,j) for j in range(v+1)] for i in range(u+1)]
                       for s in range(self.n+1)],dtype=np.int64)
        Js=[]; Ks=[];h=np.sqrt(np.array(marg)/D)
        for o in self.orbs:
            r,c,t=o[0]; a,b=block[r],block[c]
            w=np.ones(len(P),dtype=np.int64)
            for k,s in enumerate(t):w*=mult[s,P[:,k],Q[:,k]]
            good=w>0
            i=lookup[r][ii[good]];j=lookup[c][jj[good]]
            nc=b.stop-b.start; nr=a.stop-a.start
            J=np.bincount(i*nc+j,weights=w[good],minlength=nr*nc).reshape(nr,nc).astype(np.int64)
            assert J.sum()==D
            Js.append(J)
            H=np.zeros((len(h),len(h)));outer=np.outer(h[a],h[b])
            H[a,b]=J/D/outer-outer
            Ks.append((H+H.T)*(len(o)/2))
        return D,np.array(marg),block,Js,np.array(Ks)

    def cut(self,flag):
        D,mar,block,Js,K=self.flags(*flag); O=self.orbs; N=len(O)
        for it in range(65):
            scales=[max(1,max(map(abs,row))) for row,b in self.rows]
            B=np.array([[a/s for a in row] for (row,b),s in zip(self.rows,scales)])
            b=np.array([rhs/s for (row,rhs),s in zip(self.rows,scales)])
            lp=linprog(np.r_[np.zeros(N),1.],A_ub=np.column_stack([B,-np.ones(len(B))]),
                       b_ub=b,bounds=[(0,j) for j in self.mx]+[(0,None)],method="highs")
            if not lp.success:return "solver "+str(lp.status)
            if lp.fun>1e-8:
                from fractions import Fraction
                from math import lcm
                for prec in (10**9,10**13,10**16):
                    mults=[Fraction(max(0,round(-prec*y)),int(s))
                           for y,s in zip(lp.ineqlin.marginals,scales)]
                    den=lcm(*(q.denominator for q in mults))
                    a=[0]*N; z=0; used=0
                    for q,(row,rhs) in zip(mults,self.rows):
                        if not q:continue
                        k=int(q*den);used+=1;z+=k*int(rhs)
                        for j,f in enumerate(row):a[j]+=k*int(f)
                    if sum(min(0,x)*mx for x,mx in zip(a,self.mx))>z:
                        return ("EXACT",it,used)
                return "uncertified"
            eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",lp.x[:N],K))
            if eig[0]>=-1e-6:return "passes"
            added=0
            for v in V[:,eig < -1e-6].T:
                u=v/np.sqrt(mar/D)
                u=np.rint(u*10000/max(abs(u))).astype(np.int64)
                mean=sum(m*int(u[block[r]]@mar[block[r]]) for r,m in self.M.items())
                row=[-D*len(o)*int(u[block[o[0][0]]]@J@u[block[o[0][1]]])
                     for o,J in zip(O,Js)]
                s=max(1,max(map(abs,row)))
                if np.array([a/s for a in row])@lp.x[:N]+mean**2/s>1e-8:
                    self.rows.append((row,-mean**2));added+=1
            if not added:return "stalled"
        return "cap"

for n,z,v,e in [(25,0,1,51),(25,0,2,49),(29,0,0,53),(28,0,1,51),
                 (28,0,2,49),(27,0,3,47),(26,0,4,45),(26,0,5,43),
                 (25,0,6,41),(27,1,0,50),(26,1,1,48),(25,1,2,46)]:
    M={r:m for r,m in enumerate((z,v,e)) if m}
    obj=Pairs(n,M)
    for uv in [(1,0),(1,1),(1,2),(2,2),(2,5)]:
        result=obj.cut(uv)
        print(n,M,uv,result,flush=True)
        if isinstance(result,tuple) and result[0]=="EXACT":break
```
