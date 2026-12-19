```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import numpy as np
from itertools import combinations
from collections import Counter
from time import monotonic
from fractions import Fraction
from math import lcm
from scipy.optimize import minimize, linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Resume only the pairs not excluded by the exact conflicts of turn 12.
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
bits=int("a15c3c70fdf2d90844e0d0c47fe909415aa2ff8400f02e9162fff96e001573b7fefaeb01b0529cf0132ff740233c39bb3",16)
left={i for i in range(len(pairs)) if (bits>>i)&1}
assert len(pairs)==390 and len(left)==192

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

# Use certified chords of log2(1+2^-t) on intervals with INTEGER
# endpoints, and entropy tangents below log2(sum 2^x). Each cut is
# integral after a fixed rescaling. SLSQP merely locates simultaneous
# contact points; no optimization result is used to exclude a case.
P,S=2048,1024
L=np.array([0]+[(j**P-1).bit_length() for j in range(1,S+1)],dtype=np.int64)
G=((13**P-1)//3**P).bit_length()
U=np.array([((1+(1<<t))**P-1).bit_length()-t*P for t in range(17)])
assert U[0]==P and U[16]==1
pp=np.arange(34)
stats=Counter()
roots=((0,17),)*34  # 17 is the infinite right endpoint

def certify(H,r):
    norms=np.maximum(1,np.abs(H).max(axis=1)).astype(float)
    B=H/norms[:,None]
    lp=linprog(r/norms,A_eq=np.vstack((B.T,np.ones(len(H)))),
               b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    if not lp.success or lp.fun>=-1e-10:
        return None
    ids=np.flatnonzero(lp.x>1e-10)
    Z=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist())).nullspace().to_Matrix()
    for row in Z.tolist():
        z=np.array([int(t) for t in row],dtype=object)
        if max(z)<=0:
            z=-z
        if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
            stats["exact rays"]+=1
            return ids[z!=0]
    return None

def analyze(m,s,deadline):
    bb=np.array([((m if p<17 else s)>>(p%17))&1 for p in pp])
    V=C-A[pp,bb,None,:]
    d=A[pp,bb]-A[pp,1-bb]  # t=d.h >= 0
    def node(ab,warm):
        if monotonic()>deadline:
            return "timeout",None
        lo=np.array([a for a,b in ab])
        hi=np.array([b for a,b in ab])
        finite=(hi!=17)
        den=np.where(finite,hi-lo,1)
        slope=np.where(finite,U[np.minimum(hi,16)]-U[lo],0)
        intercept=den*U[lo]-lo*slope
        capgrad=slope[:,None]*d/(P*den[:,None])
        capbase=(G+intercept/den)/P
        Tmask=np.flatnonzero(finite)
        lin=np.vstack((-d,d[Tmask]))
        rhs=np.r_[-lo,hi[Tmask]]
        tags=list(pp)+list(Tmask)
        # Solve the smooth convex epigraph relaxation. A slack on the
        # orientation constraints also permits infeasible log-band nodes.
        cache=[None,None]
        def eval_(x):
            if cache[0] is None or not np.array_equal(x,cache[0]):
                h=x[:-1]
                raw=V@h
                mx=raw.max(axis=1)
                prob=np.exp2(raw-mx[:,None])
                total=prob.sum(axis=1)
                prob/=total[:,None]
                val=mx+np.log2(total)-capbase-capgrad@h
                grad=np.einsum("pq,pqi->pi",prob,V)-capgrad
                cache[0]=x.copy()
                cache[1]=(np.r_[x[-1]-val,x[-1]+rhs-lin@h],
                          np.column_stack((-np.vstack((grad,lin)),np.ones(34+len(lin)))))
            return cache[1]
        grad=np.r_[np.zeros(16),1.]
        opt=minimize(lambda x:x[-1],np.r_[warm,1.],jac=lambda x:grad,
                     constraints={"type":"ineq","fun":lambda x:eval_(x)[0],
                                  "jac":lambda x:eval_(x)[1]},
                     bounds=[(-80,80)]*16+[(None,None)],method="SLSQP",
                     options={"maxiter":65,"ftol":2e-8})
        stats["convex proposals"]+=1
        h=opt.x[:-1]
        saved=[]
        def tangents(h):
            raw=V@h
            prob=np.exp2(raw-raw.max(axis=1)[:,None])
            prob*=S/prob.sum(axis=1)[:,None]
            k=prob.astype(np.int64)
            order=np.argsort(k-prob,axis=1)
            k[pp[:,None],order]+=(np.arange(15)[None,:]<(S-k.sum(axis=1))[:,None])
            assert (k.sum(axis=1)==S).all()
            ent=S*10*P-(k*L[k]).sum(axis=1)
            hh=P*den[:,None]*np.einsum("pq,pqi->pi",k,V)-S*slope[:,None]*d
            rr=S*(G*den+intercept)-den*ent
            return hh,rr
        for it in range(18):
            HH,RR=tangents(h)
            saved.append((HH,RR))
            H=np.vstack([lin]+[a for a,b in saved])
            r=np.concatenate([rhs]+[b for a,b in saved])
            if it or opt.x[-1]>1e-6:
                ids=certify(H,r)
                if ids is not None:
                    tg=tags+list(pp)*len(saved)
                    return "conflict",{(int(tg[i]),ab[tg[i]]) for i in ids}
            raw=V@h
            mx=raw.max(axis=1)
            lg=mx+np.log2(np.exp2(raw-mx[:,None]).sum(axis=1))
            t=d@h
            chord=capbase+capgrad@h
            if (lg-chord).max()<2e-4 and (lin@h-rhs).max()<2e-4:
                allowed=(lo+1<hi)&(lo<16)
                true=G/P+np.logaddexp2(0,-t)
                gap=np.where(allowed,lg-true,-1e10)
                p=int(np.argmax(gap))
                if gap[p]<1e-6:
                    return "point",np.r_[h,0.]
                a,b=ab[p]
                cut=min(16,b-1,max(a+1,int(round(t[p]))))
                # Do not make a nearly useless split in the tail.
                if b==17 and a==0:
                    cut=min(5,max(2,cut))
                children=((a,cut),(cut,b))
                if t[p]>cut:
                    children=children[::-1]
                uni=set()
                stats["splits"]+=1
                for new in children:
                    child=ab[:p]+(new,)+ab[p+1:]
                    typ,res=node(child,h)
                    if typ!="conflict" or (p,new) not in res:
                        return typ,res
                    uni|=res-{(p,new)}
                return "conflict",uni|{(p,ab[p])}
            norm=np.maximum(1,np.abs(H).max(axis=1))
            # The exact ray test has not succeeded. Seek other useful
            # contact points, without growing a global tangent matrix.
            Hf=H/norm[:,None]; rf=r/norm
            lp=linprog([0]*16+[1],A_ub=np.vstack((
                       np.column_stack((Hf,np.zeros(len(r)))),
                       np.column_stack((np.vstack((np.eye(16),-np.eye(16))),-np.ones(32))))),
                       b_ub=np.r_[rf,np.zeros(32)],bounds=(None,None),method="highs")
            if not lp.success:
                return "unresolved",None
            h=lp.x[:16]
        return "unresolved",None
    return node(roots,np.zeros(16))

def cls(res,m,s):
    U=[sum(1<<(p%17) for p in {p for p,ab in res} if p//17==t) for t in range(2)]
    W=[U[0]&m,U[1]&s]
    for refl in (False,True):
        us=[rot(rev(u),-2-step) for u,step in zip(U,(4,7))] if refl else U
        vs=[rot(rev(u^v),-2-step) for u,v,step in zip(U,W,(4,7))] if refl else W
        for k in range(17):
            yield tuple(rot(x,k) for x in (us[0],vs[0],us[1],vs[1]))

start=monotonic()
counts=Counter()
for i in np.random.default_rng(1713).permutation(sorted(left)):
    if i not in left:
        continue
    if monotonic()-start>246:
        break
    m,s=pairs[i]
    typ,res=analyze(m,s,min(start+250,monotonic()+9))
    counts[typ]+=1
    if typ=="conflict":
        cuts=list(cls(res,m,s))
        left={j for j in left if not any(pairs[j][0]&a==b and pairs[j][1]&c==d
                                          for a,b,c,d in cuts)}
        assert i not in left
    if typ=="point":
        w=[max(1,round(10**12*x)) for x in np.exp2(res-max(res))]
        scores=[3*sum(w[i]*w[j] for i,j in c)-13*sum(w[i]*w[j] for i,j in a)
                for c,a in zip(ec,ei)]
        print("point",i,"integer cells",w,"exact maximum score",max(scores),flush=True)
        if max(scores)<0:
            break
    if sum(counts.values()) in (1,5,20,50,100) or not left:
        print("outcomes",dict(counts),"left",len(left),"stats",dict(stats),
              "elapsed",round(monotonic()-start,1),flush=True)
print("remaining",len(left),"bitset",hex(sum(1<<int(i) for i in left)),
      "outcomes",dict(counts),"stats",dict(stats),flush=True)
if not left:
    print("UNIVERSAL max(3C-13I)>=0; continuity includes every boundary face.")
```
