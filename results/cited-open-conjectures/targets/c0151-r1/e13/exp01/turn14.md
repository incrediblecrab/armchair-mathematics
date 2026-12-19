```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import numpy as np
from itertools import combinations
from collections import Counter
from math import isqrt, lcm
from fractions import Fraction
from time import monotonic
from scipy.optimize import minimize, linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

n,F=17,(1<<17)-1
def rot(x,k):
    k%=17
    return ((x<<k)&F)|(x>>(17-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
first=[18797,19245,19275,18733]
sr=[18797,19245,19277,19301,19813,21323,2861,4699,4811,4953,6505,6731,6745,
    6985,11557,18733,18765,18789,19019,19021,2349,2409,4683,4697,4809,4937,
    6729,18725,4681]
sec=np.array(sorted({rot(z,k) for s in sr for z in (s,F^rev(s)) for k in range(n)}))
pairs=[]
for f in first:
    r=np.full(len(sec),F)
    for _ in range(n):
        r&=((f&rot(r,-4))|rot((F^f)&r,4)|(sec&rot(r,-7))|rot((F^sec)&r,7))
    pairs.extend((f,int(s)) for s in sec[r==0])
i=int("800000000000000000000000000000000",16).bit_length()-1
print("last joint orientation",i,pairs[i],flush=True)

E=np.eye(17,dtype=np.int64)
C,A,ec,ei=[],[],[],[]
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    part=np.repeat(range(5),lens)
    cc=[(i,j) for i,j in combinations(range(n),2)
        if min(j-i,n-j+i)<=2 and part[i]!=part[j]]
    for s in range(n):
        c=[((i+s)%n,(j+s)%n) for i,j in cc]
        a=[((s+t)%n,(s+t+3)%n) for t in (0,step)]
        ec.append(c);ei.append(a)
        C.append([E[i]+E[j] for i,j in c])
        A.append([E[i]+E[j] for i,j in a])
C,A=np.array(C)[:,:,:16],np.array(A)[:,:,:16]

# Use quarter-bit chords with endpoints rounded in the safe direction.
P,S,grid,T=4096,2048,4,65
L=np.array([0]+[(j**P-1).bit_length() for j in range(1,S+1)],dtype=np.int64)
G=((13**P-1)//3**P).bit_length()
U=[]
for j in range(T):
    target=1<<(4*40-j)
    y=isqrt(isqrt(target))
    y+=int(y**4<target)
    assert (y-1)**4<target<=y**4
    U.append((((1<<40)+y)**P-1).bit_length()-40*P)
U=np.array(U)
assert U[0]==P and U[-1]==1
stats=Counter()

def exact_ray(H,r,norm):
    B=H/norm[:,None]
    rr=r/norm
    g=linprog(rr,A_eq=np.vstack((B.T,np.ones(len(H)))),
              b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    if not g.success or g.fun>=-1e-12:
        return None
    for tol in (1e-9,1e-13,0):
        ids=np.flatnonzero(g.x>tol)
        M=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for y in M.nullspace().to_Matrix().tolist():
            z=np.array([int(t) for t in y],dtype=object)
            if max(z)<=0:
                z=-z
            if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
                stats["integer rays"]+=1
                return ids[z!=0]
    return None

def analyze(ms,deadline):
    pp=np.array([17*t+j for t,m in ms for j in range(17)])
    b=np.array([(m>>j)&1 for t,m in ms for j in range(17)])
    N=len(b); jj=np.arange(N)
    V=C[pp]-A[pp,b,None,:]
    d=A[pp,b]-A[pp,1-b]
    def node(ab,warm):
        if monotonic()>deadline:
            return "timeout",None
        lo=np.array([a for a,b in ab])
        hi=np.array([b for a,b in ab])
        finite=(hi!=T); ff=np.flatnonzero(finite)
        den=np.where(finite,hi-lo,1)
        slope=np.where(finite,U[np.minimum(hi,T-1)]-U[lo],0)
        intercept=den*U[lo]-lo*slope
        capgrad=grid*slope[:,None]*d/(P*den[:,None])
        capbase=(G+intercept/den)/P
        lin=grid*np.vstack((-d,d[ff]))
        rhs=np.r_[-lo,hi[ff]]
        tags=list(jj)+list(ff)
        cache=[None,None]
        def eval_(x):
            if cache[0] is None or not np.array_equal(x,cache[0]):
                h=x[:-1]; raw=V@h; mx=raw.max(axis=1)
                prob=np.exp2(raw-mx[:,None]); total=prob.sum(axis=1)
                prob/=total[:,None]
                val=mx+np.log2(total)-capbase-capgrad@h
                gr=np.einsum("pq,pqi->pi",prob,V)-capgrad
                cache[0]=x.copy()
                cache[1]=(np.r_[x[-1]-val,x[-1]+(rhs-lin@h)/grid],
                          np.column_stack((-np.vstack((gr,lin/grid)),np.ones(N+len(lin)))))
            return cache[1]
        grad=np.r_[np.zeros(16),1.]
        opt=minimize(lambda x:x[-1],np.r_[warm,1.],jac=lambda x:grad,
                     constraints={"type":"ineq","fun":lambda x:eval_(x)[0],
                                  "jac":lambda x:eval_(x)[1]},
                     bounds=[(-140,140)]*16+[(None,None)],method="SLSQP",
                     options={"maxiter":120,"ftol":5e-11})
        stats["nodes"]+=1
        h=opt.x[:-1]; hhs=[lin]; rrs=[rhs]
        for it in range(40):
            raw=V@h
            mx=raw.max(axis=1)
            prob=np.exp2(raw-mx[:,None]); tot=prob.sum(axis=1)
            lg=mx+np.log2(tot)
            prob*=S/tot[:,None]
            k=prob.astype(np.int64)
            order=np.argsort(k-prob,axis=1)
            k[jj[:,None],order]+=(np.arange(15)[None,:]<(S-k.sum(axis=1))[:,None])
            assert (k.sum(axis=1)==S).all()
            ent=S*11*P-(k*L[k]).sum(axis=1)
            hhs.append(P*den[:,None]*np.einsum("pq,pqi->pi",k,V)-S*grid*slope[:,None]*d)
            rrs.append(S*(G*den+intercept)-den*ent)
            H=np.vstack(hhs); r=np.concatenate(rrs)
            # Strip row content before exact nullspaces; equivalent integer inequalities.
            common=np.gcd(np.gcd.reduce(np.abs(H),axis=1),np.abs(r))
            common=np.maximum(1,common)
            H=H//common[:,None]; r=r//common
            norm=np.maximum(1,np.abs(H).max(axis=1)).astype(float)
            if it or opt.x[-1]>1e-8:
                ids=exact_ray(H,r,norm)
                if ids is not None:
                    tg=tags+list(jj)*(it+1)
                    return "conflict",{(int(tg[q]),ab[tg[q]]) for q in ids}
            t=d@h
            if (lg-capbase-capgrad@h).max()<2e-4 and (lin@h-rhs).max()<8e-4:
                gap=np.where((lo+1<hi)&(lo<T-1),lg-G/P-np.logaddexp2(0,-t),-1e10)
                p=int(np.argmax(gap))
                if gap[p]<1e-7:
                    return "point",np.r_[h,0.]
                a,bnd=ab[p]
                cut=min(T-1,bnd-1,max(a+1,int(round(grid*t[p]))))
                if ab[p]==(0,T):
                    cut=min(20,max(6,cut))
                children=((a,cut),(cut,bnd))
                if grid*t[p]>cut:
                    children=children[::-1]
                uni=set()
                for new in children:
                    typ,res=node(ab[:p]+(new,)+ab[p+1:],h)
                    if typ!="conflict" or (p,new) not in res:
                        return typ,res
                    uni|=res-{(p,new)}
                return "conflict",uni|{(p,ab[p])}
            Hf=H/norm[:,None]; rf=r/norm
            reg=np.column_stack((np.vstack((np.eye(16),-np.eye(16))),-np.ones(32)))
            lp=linprog([0]*16+[1],A_ub=np.vstack((np.column_stack((Hf,np.zeros(len(r)))),reg)),
                       b_ub=np.r_[rf,np.zeros(32)],bounds=(None,None),method="highs")
            if not lp.success:
                print("uncertified",lp.status,"orientation",ms,"bands",
                      [(p,x) for p,x in enumerate(ab) if x!=(0,T)],
                      "node slack",opt.x[-1],flush=True)
                return "unresolved",None
            h=lp.x[:16]
        return "limit",None
    return node(((0,T),)*N,np.zeros(16))

def replay(h,ps):
    best=None
    for scale in (10,1000,10**7,10**15):
        w=[max(1,round(scale*float(x))) for x in np.exp2(h-max(h))]
        cv=[sum(w[i]*w[j] for i,j in c) for c in ec]
        iv=[sum(w[i]*w[j] for i,j in a) for a in ei]
        ratio=max(Fraction(cv[p],iv[p]) for p in ps)
        if best is None or ratio<best[0]:
            best=(ratio,w,max(3*cv[p]-13*iv[p] for p in ps),
                  max(3*c-13*a for c,a in zip(cv,iv)))
    return best

start=monotonic()
m,s=pairs[i]
jobs=[[(0,m),(1,s)]]+[[(0,m)] for m in first]+[[(1,s)] for s in sr]
out=Counter()
for job in jobs:
    if monotonic()-start>240:
        break
    before=stats.copy()
    typ,res=analyze(job,min(start+245,monotonic()+35))
    out[len(job),job[0][0],typ]+=1
    print("orientations",job,typ,"node/ray counts",dict(stats-before),
          replay(res,[17*t+p for t,m in job for p in range(n)]) if typ=="point" else "",
          flush=True)
    if len(job)==2 and typ=="conflict":
        print("Together with turns 7, 12 and 13 this covers the whole simplex.",flush=True)
print("summary",dict(out),"elapsed",round(monotonic()-start,1),flush=True)
```
