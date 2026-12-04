```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
from itertools import product
from math import comb, lcm
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def comp(k,m):
    if m == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for t in comp(k-i,m-1):
                yield (i,)+t

U = np.array(list(comp(2,9)),dtype=np.int16)
V = np.array(list(comp(5,9)),dtype=np.int16)
P = np.repeat(U,len(V),axis=0)
Q = np.tile(V,(len(U),1))
def free_types(axis):
    p=P.reshape(-1,3,3).sum(axis)
    q=Q.reshape(-1,3,3).sum(axis)
    return (((p[:,0]*3+p[:,1])*6+q[:,0])*6+q[:,1]).astype(int)
fi,fj=free_types(2),free_types(1)

def trans(t):
    return tuple(t[3*i+j] for j in range(3) for i in range(3))

class Model:
    def __init__(self,n,cts):
        self.n=n; self.cts=cts
        sizes={r:(r,7-r,n-7) for r in cts}
        D=C(n,2)*C(n-2,5); self.D=D
        # A feature specifies the intersections of a free (2,5)-flag
        # with one member. Its marginal multiplicity is an exact integer.
        marg=[]; code={}; block={}
        for r in cts:
            lo=len(marg)
            ix=np.full(324,-1)
            for p in comp(2,3):
                for q in comp(5,3):
                    a=np.prod([C(s,i)*C(s-i,j) for s,i,j in zip(sizes[r],p,q)],dtype=object)
                    if a:
                        ix[((p[0]*3+p[1])*6+q[0])*6+q[1]]=len(marg)-lo
                        marg.append(int(a))
            code[r]=ix; block[r]=slice(lo,len(marg))
            assert sum(marg[lo:])==D
        self.block=block; self.mar=np.array(marg,dtype=np.int64)
        self.dim=len(marg); N=self.dim
        h=np.sqrt(self.mar/D)
        mult=np.zeros((n+1,3,6),dtype=np.int64)
        for s,i,j in product(range(n+1),range(3),range(6)):
            mult[s,i,j]=C(s,i)*C(s-i,j)
        self.keys=[]; self.orbits=[]; self.joint=[]; cov=[]
        for r,c in product(cts,repeat=2):
            if r>c:continue
            for p in comp(c,3):
                for q in comp(7-c,3):
                    f=tuple(s-i-j for s,i,j in zip(sizes[r],p,q))
                    if min(f)<0:continue
                    t=tuple(z for row in zip(p,q,f) for z in row)
                    diag=not any(t[i] for i in (1,2,3,5,6,7))
                    if not(t[1]+t[3] or diag):continue
                    if r==c and trans(t)<t:continue
                    orb=[(r,c,t)]
                    if (c,r,trans(t))!=orb[0]:orb.append((c,r,trans(t)))
                    self.keys.append((r,c,t));self.orbits.append(orb)
                    w=np.ones(len(P),dtype=np.int64)
                    for j,s in enumerate(t):w*=mult[s,P[:,j],Q[:,j]]
                    nz=w>0
                    a=code[r][fi[nz]]; b=code[c][fj[nz]]
                    nr=block[r].stop-block[r].start
                    nc=block[c].stop-block[c].start
                    assert min(a)>=0 and min(b)>=0
                    J=np.bincount(a*nc+b,weights=w[nz],minlength=nr*nc).reshape(nr,nc).astype(np.int64)
                    assert J.sum()==D
                    self.joint.append(J)
                    H=np.zeros((N,N)); outer=np.outer(h[block[r]],h[block[c]])
                    H[block[r],block[c]]=J/D/outer-outer
                    cov.append((H+H.T)*(len(orb)/2))
        self.cov=np.array(cov)
        self.layers=[]
        for r in cts:
            for k in product(*(range(s+1) for s in sizes[r])):
                row=[sum(C(t[2],k[0]-t[0])*C(t[5],k[1]-t[3])*C(t[8],k[2]-t[6])
                         for a,b,t in orb if a==r) for orb in self.orbits]
                den=C(r,k[0])*C(7-r,k[1])*C(n-7,k[2])
                if max(row):self.layers.append((r,row,den))

    def solve(self,M,usefold):
        n=self.n; keys=self.keys; orbs=self.orbits
        N=len(keys); D=self.D; g=sum((3-r)*M[r] for r in self.cts)-52
        E=[]; A=[]
        for r,c in product(self.cts,repeat=2):
            if r>c:continue
            E.append(([sum(a==r and b==c for a,b,t in orb) for orb in orbs],M[r]*M[c]))
            if r==c:
                E.append(([int(a==r and a==b and not any(t[j] for j in (1,2,3,5,6,7)))
                           for a,b,t in keys],M[r]))
        for r,row,den in self.layers:A.append((row,den*M[r]))
        if usefold:
            for r in self.cts:
                sizes=(r,7-r,n-7)
                for i,j,flip in product(range(3),range(3),(False,True)):
                    num=sizes[i]*(sizes[j]-(i==j))
                    if not num:continue
                    def gain(b,x,y):
                        S=3-b
                        if x==2:
                            return (1 if y==0 else -1 if y==1 else 0) if flip else 0
                        if y==2:return 0
                        if (x==y)==flip:return -S
                        return S+1 if y==0 else S-1
                    row=[sum(t[3*i+x]*(t[3*j+y]-int(i==j and x==y))*gain(b,x,y)
                             for a,b,t in orb if a==r for x,y in product(range(3),repeat=2))
                         for orb in orbs]
                    A.append((row,-num*M[r]*g))
        ubvar=[M[r]*M[c] for r,c,t in keys]
        def norm(rows):
            scales=[max(1,max(map(abs,row))) for row,b in rows]
            return (np.array([[v/s for v in row] for (row,b),s in zip(rows,scales)]),
                    np.array([b/s for (row,b),s in zip(rows,scales)]),scales)
        F,f,fs=norm(E)
        for it in range(100):
            B,b,bs=norm(A)
            lp=linprog(np.r_[np.zeros(N),1.],
                       A_eq=np.column_stack([F,np.zeros(len(F))]),b_eq=f,
                       A_ub=np.column_stack([B,-np.ones(len(B))]),b_ub=b,
                       bounds=(0,None),method="highs")
            if not lp.success:return ("solver",lp.status,it)
            if lp.fun>1e-8:
                # Check Farkas separation with integer arithmetic; LP status alone
                # does not count. Negative residual columns use x <= M_r M_c.
                for prec in (10**9,10**13,10**16):
                    terms=[]
                    for rows,ds,ss,isineq in ((A,lp.ineqlin.marginals,bs,True),
                                              (E,lp.eqlin.marginals,fs,False)):
                        for (row,rhs),y,s in zip(rows,ds,ss):
                            k=round(-y*prec)
                            if isineq:k=max(0,k)
                            if k:terms.append((row,rhs,k,s))
                    den=lcm(*(v[3] for v in terms))
                    a=[0]*N; z=0
                    for row,rhs,k,s in terms:
                        u=int(k)*(den//int(s));z+=u*int(rhs)
                        for j,t in enumerate(row):a[j]+=u*int(t)
                    if sum(min(0,t)*mx for t,mx in zip(a,ubvar))>z:
                        return ("EXACT exclusion",it,len(terms))
                return ("unverified",it,lp.fun)
            H=np.einsum("i,ijk->jk",lp.x[:N],self.cov)
            ev,V=np.linalg.eigh(H)
            if ev[0]>=-2e-6:return ("passes",it,round(ev[0],8))
            for v in V[:,ev < -2e-6].T:
                u=v/np.sqrt(self.mar/D)
                u=np.rint(u*50000/max(abs(u))).astype(np.int64)
                mean=sum(M[r]*int(u[self.block[r]]@self.mar[self.block[r]]) for r in self.cts)
                row=[-D*len(orb)*int(u[self.block[r]]@J@u[self.block[c]])
                     for (r,c,t),J,orb in zip(keys,self.joint,orbs)]
                mx=max(1,max(map(abs,row)))
                if (np.array([a/mx for a in row])@lp.x[:N]+mean**2/mx)>1e-8:
                    A.append((row,-mean**2))
        return ("cap",it,ev[0])

for n in (24,23,22):
    for cts,counts in [((2,),[{2:53}]),((1,2),[{1:i,2:53-2*i} for i in (1,2,3)])]:
        m=Model(n,cts)
        for counts_i in counts:
            a=m.solve(counts_i,False)
            print(n,counts_i,"without descent",a,flush=True)
            if a[0]!="EXACT exclusion":
                print(n,counts_i,"with equal/opposite folds",m.solve(counts_i,True),flush=True)
```
