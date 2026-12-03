```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Work in base-two log masses. If d=log2(smaller/larger)<=0, use
# log2(1+2^d) <= max(7/40, 1+11*d/40). Both pieces meet at -3;
# convexity proves the chord bound, and (9/8)^40 <= 2^7 verifies
# the breakpoint. Unlike tangents to exp, log-sum tangents have bounded
# slopes even when several masses approach zero.
assert 9**40 <= 2**7 * 8**40
n,F,S,P = 17,(1<<17)-1,1024,4096
first = [18797,19245,19275,18733]
second_reps = [18797,19245,19277,19301,19813,21323,2861,4699,4811,4953,
               6505,6731,6745,6985,11557,18733,18765,18789,19019,19021,
               2349,2409,4683,4697,4809,4937,6729,18725,4681]
def rot(x,k):
    k %= n
    return ((x<<k)&F) | (x>>(n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
second=np.array(sorted({rot(z,k) for s in second_reps for z in (s,F^rev(s))
                        for k in range(n)}))
pairs=[]
for m in first:
    r=np.full(len(second),F)
    for _ in range(n):
        r &= ((m&rot(r,-4)) | rot((F^m)&r,4) |
              (second&rot(r,-7)) | rot((F^second)&r,7))
    pairs.extend((m,int(s)) for s in second[r==0])
assert len(pairs)==390
E=np.eye(n,dtype=np.int64)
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
dr=A[:,::-1]-A
# For alpha=k/S, log2(sum 2^x) >= alpha.x+H(alpha). Bound H
# below by exact integer bit lengths; no floating logarithm enters a proof.
L=np.array([0]+[(j**P-1).bit_length() for j in range(1,S+1)],dtype=np.int64)
assert L[S]==10*P
G=((13**P-1)//(3**P)).bit_length()
assert 13**P <= 2**G * 3**P
stats=Counter()
pool=[{} for _ in range(34)]
def tangent(p,k):
    h=S*10*P-int(k@L[k])
    row=tuple(k@C[p])
    if h>pool[p].get(row,-10**18):
        pool[p][row]=h
        return True
    return False
def shares(x):
    z=np.exp2(x-x.max())
    a=S*z/z.sum()
    k=np.floor(a).astype(np.int64)
    t=S-int(k.sum())
    if t:
        k[np.argsort(k-a)[:t]]+=1
    assert k.sum()==S
    return k
for p in range(34):
    tangent(p,shares(np.zeros(15)))

# Exact Farkas reconstruction from the support of a proposed dual ray.
def conflict(H,r,rn):
    G=linprog(r/rn,A_eq=np.vstack(((H/rn[:,None]).T,np.ones(len(r)))),
              b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    if not G.success or G.fun>=0:
        return None
    for tol in (1e-10,1e-13,0):
        ids=np.flatnonzero(G.x>tol)
        M=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for y in M.nullspace().to_Matrix().tolist():
            z=np.array([int(t) for t in y],dtype=object)
            if max(z)<=0:
                z=-z
            if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
                return ids[z!=0]
    return None

def analyze(pb,mode,end):
    while monotonic()<end:
        hs,rs,tags=[],[],[]
        for p,b in pb:
            m=mode.get(p,0)
            d=dr[p,b]
            hs.append(d);rs.append(0);tags.append((p,b,0))
            if m:
                hs.append(d if m==1 else -d)
                rs.append(-3 if m==1 else 3);tags.append((p,b,m))
            dd=pool[p]
            # 40*S*P times the log inequality, all entries integral.
            mat=40*P*(np.array(list(dd),dtype=np.int64)-S*A[p,b])
            if m==2:
                mat-=11*S*P*d
            rhs=(40*S*G+(7 if m==1 else 40)*S*P
                 -40*np.fromiter(dd.values(),dtype=np.int64))
            hs.extend(mat);rs.extend(rhs);tags.extend([(p,b,m)]*len(dd))
        H,r=np.array(hs,dtype=np.int64),np.array(rs,dtype=np.int64)
        rn=np.maximum(1,np.abs(H).max(axis=1)).astype(float)
        # Minimize the largest absolute log mass; avoids arbitrarily
        # extreme feasible points when generating new entropy tangents.
        HH=np.column_stack((H/rn[:,None],np.zeros(len(r))))
        reg=np.column_stack((np.vstack((np.eye(16),-np.eye(16))),-np.ones(32)))
        lp=linprog([0]*16+[1],A_ub=np.vstack((HH,reg)),b_ub=np.r_[r/rn,np.zeros(32)],
                   bounds=(None,None),method="highs")
        stats["LP"]+=1
        if lp.status==2:
            ids=conflict(H,r,rn)
            if ids is None:
                return "numerical",None
            stats["exact Farkas"]+=1
            return "conflict",{tags[i] for i in ids}
        if not lp.success:
            return "numerical",None
        x=lp.x[:16]
        best=None
        added=False
        for p,b in pb:
            m=mode.get(p,0)
            d=dr[p,b]@x
            xx=(C[p]-A[p,b])@x
            k=shares(xx)
            lower=k@xx/S+10-(k@L[k])/(S*P)
            cap=G/P+(7/40 if m==1 else (1+11*d/40 if m==2 else 1))
            if lower>cap+1e-8:
                added |= tangent(p,k)
            if not m:
                gap=lower-G/P-max(7/40,1+11*d/40)
                if gap>1e-8 and (best is None or gap>best[0]):
                    best=(gap,p,b,d)
                    tangent(p,k)
        if added:
            continue
        if best is None:
            return "point",np.r_[x,0.]
        _,p,b,d=best
        stats["splits"]+=1
        union=set()
        for m in ((2,1) if d<-3 else (1,2)):
            mode[p]=m
            typ,y=analyze(pb,mode,end)
            del mode[p]
            if typ!="conflict" or (p,b,m) not in y:
                return typ,y
            union |= y-{(p,b,m)}
        return "conflict",union|{(p,b,0)}
    return "timeout",None

def replay(h):
    x=np.exp2(h-np.max(h))
    best=None
    for scale in (10,1000,10**7,10**14):
        w=[max(1,int(round(scale*y))) for y in x]
        cv=[sum(w[i]*w[j] for i,j in cc) for cc in ec]
        iv=[sum(w[i]*w[j] for i,j in aa) for aa in ei]
        rat=max(Fraction(c,a) for c,a in zip(cv,iv))
        if best is None or rat<best[0]:
            best=(rat,w,max(3*c-13*a for c,a in zip(cv,iv)))
    return best

def classes(conf,m,s):
    U=[sum(1<<(p%17) for p,b in {(p,b) for p,b,z in conf} if p//17==t)
       for t in range(2)]
    W=[U[0]&m,U[1]&s]
    for refl in (False,True):
        us=[rot(rev(u),-2-step) for u,step in zip(U,(4,7))] if refl else U
        vs=[rot(rev(u^v),-2-step) for u,v,step in zip(U,W,(4,7))] if refl else W
        for k in range(n):
            yield tuple(rot(x,k) for x in (us[0],vs[0],us[1],vs[1]))

start=monotonic()
left=set(range(len(pairs)))
rng=np.random.default_rng(1712)
order=rng.permutation(len(pairs))
counts=Counter()
for i in order:
    if monotonic()-start>242:
        break
    if i not in left:
        continue
    m,s=pairs[i]
    typ,res=analyze([(p,((m if p<17 else s)>>(p%17))&1) for p in range(34)],
                    {},min(start+245,monotonic()+9))
    counts[typ]+=1
    if typ=="conflict":
        cls=list(classes(res,m,s))
        left={j for j in left if not any(pairs[j][0]&a==b and pairs[j][1]&c==d
                                          for a,b,c,d in cls)}
        assert i not in left
    if typ=="point":
        best=replay(res)
        print("entropy-envelope survivor",i,(m,s),"exact ratio, cells, max score",
              best,flush=True)
        if best[-1]<0:
            print("actual strict partition failure; spectral check needed",flush=True)
            break
    if sum(counts.values()) in (1,5,20,50,100,200) or not left:
        print("outcomes",dict(counts),"left",len(left),"stats",dict(stats),
              "elapsed",round(monotonic()-start,1),flush=True)
print("remaining",len(left),"bitset in original 390-pair order",
      hex(sum(1<<int(i) for i in left)),"outcomes",dict(counts),
      "stats",dict(stats),"stored entropy tangents",sum(map(len,pool)),flush=True)
if not left:
    print("UNIVERSAL max(3C-13I)>=0, including zero masses by continuity.")
```
