```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from itertools import combinations
from fractions import Fraction as Q
from time import monotonic
from collections import Counter
from math import factorial
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Resume from the exactly verified eliminations in turn 7.
first = [18797,19245,19275,18733]
second_reps = [18797,19245,19277,19301,19813,21323,2861,4699,4811,4953,
               6505,6731,6745,6985,11557,18733,18765,18789,19019,19021,
               2349,2409,4683,4697,4809,4937,6729,18725,4681]
n, F, D, S = 17, (1<<17)-1, 4096, 64
def rot(x,k):
    k %= n
    return ((x<<k)&F) | (x>>(n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
second = np.array(sorted({rot(z,k) for m in second_reps
                          for z in (m,F^rev(m)) for k in range(n)}))
pending = []
for m in first:
    R = np.full(len(second),F)
    for _ in range(n):
        R &= ((m&rot(R,-4)) | rot((F^m)&R,4) |
              (second&rot(R,-7)) | rot((F^second)&R,7))
    pending.extend((m,int(s)) for s in second[R==0])
assert len(pending)==390

E = np.eye(n,dtype=np.int64)
C,A,ec,ei = [],[],[],[]
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        part = np.roll(np.repeat(range(5),lens),s)
        cc = [(i,j) for i,j in combinations(range(n),2)
              if min(j-i,n-j+i)<=2 and part[i]!=part[j]]
        aa = [((s+t)%n,(s+t+3)%n) for t in (0,step)]
        ec.append(cc); ei.append(aa)
        C.append([E[i]+E[j] for i,j in cc])
        A.append([E[i]+E[j] for i,j in aa])
C,A = np.array(C),np.array(A)
V = {(p,b):(C[p]-A[p,b])[:,:16] for p in range(34) for b in (0,1)}
dr = {(p,b):(A[p,1-b]-A[p,b])[:16] for p,b in V}

def log_interval(x):
    z=(x-1)/(x+1)
    t=z
    a=Q(0)
    for j in range(28):
        a+=2*t/(2*j+1)
        t*=z*z
    err=2*abs(t)/(57*(1-z*z))
    return a-err,a+err
l2,u2=log_interval(Q(2))
K=np.array(sorted(set(range(17)) | set(range(16,129,2)) |
                  set(range(128,385,4)) | set(range(384,1025,16))))
B=[]
for k in map(int,K):
    if not k:
        B.append(0); continue
    x,e=Q(k,S),0
    while x<1:
        x*=2; e-=1
    while x>=2:
        x/=2; e+=1
    upper=log_interval(x)[1]+e*(u2 if e>=0 else l2)
    B.append((D*k*(1-upper))//1)
B=np.array(B,dtype=np.int64)
# D exp(-t/4) <= U[t], by a rational lower Taylor bound on exp(t/4).
U=[]
for t in range(33):
    den=sum(Q(t,4)**j/factorial(j) for j in range(49))
    U.append(-((-D/den)//1))
assert U[0]==D and U[-1]==2
fac=13*S
root=(0,None)
cuts={key:{} for key in V}
def add(key,ix):
    row=tuple(3*(K[ix]@V[key]))
    rhs=-3*int(B[ix].sum())
    if rhs<cuts[key].get(row,10**18):
        cuts[key][row]=rhs
        return True
    return False
for key in V:
    add(key,np.full(15,int(np.flatnonzero(K==S)[0])))

def cap(ab):
    a,b=ab
    if b is None:
        return 1,0,U[a]
    m=b-a
    delta=U[b]-U[a]
    return m,delta,m*U[a]-a*delta

stats=Counter()
def conflict(H,r,rn):
    # Floating LPs only propose supports. Accept a pruning step solely
    # after finding a nonnegative integer dependence with negative RHS.
    G=linprog(r/rn,A_eq=np.vstack(((H/rn[:,None]).T,np.ones(len(r)))),
              b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    assert G.success and G.fun<0,G.message
    for tol in (1e-9,1e-12,0):
        ids=np.flatnonzero(G.x>tol)
        M=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for y in M.nullspace().to_Matrix().tolist():
            z=[int(x) for x in y]
            if max(z)<=0:
                z=[-x for x in z]
            if min(z)>=0 and sum(x*int(r[i]) for x,i in zip(z,ids))<0:
                assert all(x==0 for x in np.array(z,dtype=object)@H[ids])
                return [int(i) for i,x in zip(ids,z) if x]
    raise ArithmeticError("unverified LP conflict")

def decide(pb,modes,deadline):
    while True:
        if monotonic()>deadline:
            return "timeout",None
        hs,rs,src=[],[],[]
        for key in pb:
            ab=modes.get(key,root)
            a,b=ab
            tag=(key,ab)
            d=dr[key]
            hs.append(4*d); rs.append(-a); src.append(tag)
            if b is not None:
                hs.append(-4*d); rs.append(b); src.append(tag)
            m,j,c=cap(ab)
            dic=cuts[key]
            hh=D*m*np.array(list(dic),dtype=np.int64)+4*fac*j*d
            rr=m*np.fromiter(dic.values(),dtype=np.int64)+fac*(D*m+c)
            hs.extend(hh); rs.extend(rr); src.extend([tag]*len(dic))
        H,r=np.array(hs,dtype=np.int64),np.array(rs,dtype=np.int64)
        rn=np.maximum(1,np.abs(H).max(axis=1)).astype(float)
        L=linprog(np.zeros(16),A_ub=H/rn[:,None],b_ub=r/rn,
                  bounds=(None,None),method="highs")
        stats["LP"]+=1
        if L.status==2:
            ids=conflict(H,r,rn)
            stats["integer conflicts"]+=1
            return "conflict",{src[i] for i in ids}
        assert L.success,L.message
        h=L.x
        added=False
        best=None
        for key in pb:
            ab=modes.get(key,root)
            a,b=ab
            m,j,c=cap(ab)
            t=-4*(dr[key]@h)
            x=V[key]@h
            ix=(D*x[:,None]*K+B).argmax(axis=1)
            lower=3*(K[ix]@x+B[ix].sum()/D)
            upper=fac*(1+(c+j*t)/(D*m))
            if lower>upper+1e-6:
                added |= add(key,ix)
            else:
                hi=32 if b is None else b-1
                if a<hi:
                    cut=min(hi,max(a+1,int(np.rint(t))))
                    # Rank branch points by how much they tighten the
                    # current bound, clipped to the actual need.
                    v=fac*(1+np.exp(min(0.,-t/4)))
                    score=min(upper-v,lower-v)
                    if score>1e-7 and (best is None or score>best[0]):
                        best=(score,key,cut)
        if added:
            continue
        if best is None:
            return "point",np.r_[h,0.]
        _,key,cut=best
        old=modes.get(key,root)
        unions=set()
        stats["splits"]+=1
        for new in ((old[0],cut),(cut,old[1])):
            modes[key]=new
            typ,res=decide(pb,modes,deadline)
            modes[key]=old
            if typ!="conflict" or (key,new) not in res:
                return typ,res
            unions |= res-{(key,new)}
        return "conflict",unions|{(key,old)}

def replay(h,pp):
    # Rounding after normalizing the largest cell avoids large integers.
    for scale in (10**3,10**6,10**12,10**18):
        w=[max(1,round(scale*float(x))) for x in np.exp(h-max(h))]
        vals=[3*sum(w[i]*w[j] for i,j in ec[p])
              -13*sum(w[i]*w[j] for i,j in ei[p]) for p in pp]
        if max(vals)<0:
            return w,max(vals)
    return None

start=monotonic()
for m in first:
    pb=[(p,(m>>p)&1) for p in range(n)]
    typ,data=decide(pb,{},min(start+85,monotonic()+22))
    if typ=="conflict":
        pending=[pair for pair in pending if pair[0]!=m]
    print("first type",m,typ,
          replay(data,range(17)) if typ=="point" else "",
          "remaining joint pairs",len(pending),"stats",dict(stats),flush=True)

rng=np.random.default_rng(1708)
rng.shuffle(pending)
joint=0
while pending and monotonic()-start<246:
    m,s=pending[-1]
    pb=[(p,((m if p<17 else s)>>(p%17))&1) for p in range(34)]
    typ,data=decide(pb,{},start+250)
    if typ=="timeout":
        break
    if typ=="point":
        print("JOINT outer-bound point",m,s,data.tolist(),
              "exact actual partition failure:",replay(data,range(34)),flush=True)
        break
    used={key for key,ab in data}
    us=[sum(1<<(p%17) for p,b in used if p//17==t) for t in range(2)]
    vs=[us[0]&m,us[1]&s]
    cls=[]
    for refl in (False,True):
        uu=[rot(rev(u),-2-step) for u,step in zip(us,(4,7))] if refl else us
        vv=[rot(rev(u^v),-2-step) for u,v,step in zip(us,vs,(4,7))] if refl else vs
        for k in range(n):
            cls.append(tuple(rot(x,k) for x in (uu[0],vv[0],uu[1],vv[1])))
    pending=[(f,g) for f,g in pending if not any(
        f&u==v and g&i==j for u,v,i,j in cls)]
    joint+=1
    if joint in (1,5,20,50,100) or not pending:
        print("verified joint conflicts",joint,"remaining",len(pending),
              "elapsed",round(monotonic()-start,1),flush=True)
print("remaining",len(pending),"stats",dict(stats),flush=True)
if len(pending)<=100:
    print("remaining pairs",pending,flush=True)
if not pending:
    print("UNIVERSAL: max_P(3C_P-13I_P) >= 0 on the closed simplex.")
```
