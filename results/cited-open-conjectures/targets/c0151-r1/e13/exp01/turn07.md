```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import combinations
from fractions import Fraction
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

n, N, D = 17, 1 << 17, 2048
F = N-1
E = np.eye(n, dtype=np.int64)
def rot(x,k):
    k %= n
    return ((x<<k)&F) | (x>>(n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)

B = [0]
for k in range(1,97):
    z = Fraction(k-8,k+8)
    t, l = z, 0
    for j in range(48):
        l += 2*t/(2*j+1)
        t *= z*z
    if z>0:
        l += 2*t/(97*(1-z*z))
    B.append((D*k*(1-l))//1)
B = np.asarray(B,dtype=np.int64)
K = np.arange(len(B))
C, A = [], []
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        block = np.roll(np.repeat(range(5),lens),s)
        C.append([E[i]+E[j] for i,j in combinations(range(n),2)
                  if min(j-i,n-j+i)<=2 and block[i]!=block[j]])
        A.append([E[(s+t)%n]+E[(s+t+3)%n] for t in (0,step)])
C,A = np.array(C),np.array(A)
cuts = {(p,b):{} for p in range(34) for b in (0,1)}
def add(p,b,ks):
    row = tuple(3*(ks @ (C[p]-A[p,b]))[:-1])
    rhs = -3*int(B[ks].sum())
    if rhs < cuts[p,b].get(row,10**18):
        cuts[p,b][row] = rhs
        return True
    return False
for p,b in cuts:
    add(p,b,np.full(15,8))

# d = log(smaller internal product / larger internal product) <= 0.
# exp(d) <= 1/4 on d <= -3/2, since exp(3/2)>4 by its Taylor sum
# through degree 3. On [-3/2,0], convexity gives exp(d) <= 1+d/2.
# Thus the two internal terms, divided by the larger, are bounded by
# 5/4 in the far branch and by 2+d/2 in the near branch.
# Units on both sides below are 8 times the original inequality.
def exact_conflict(H,rr):
    G = linprog(rr/(8*D), A_eq=np.vstack((H.T,np.ones(len(H)))),
                b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    assert G.success and G.fun < 0,G.message
    for tol in (1e-10,1e-13,0):
        ids = np.flatnonzero(G.x>tol)
        M = DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for row in M.nullspace().to_Matrix().tolist():
            z = [int(x) for x in row]
            if max(z)<=0:
                z = [-x for x in z]
            if min(z)>=0 and sum(x*int(rr[i]) for x,i in zip(z,ids))<0:
                assert all(x==0 for x in np.array(z,dtype=object)@H[ids])
                return [int(i) for i,x in zip(ids,z) if x]
    raise ArithmeticError("no exact Farkas verification")

stats = Counter()
def solve(pb, modes, deadline):
    while True:
        if monotonic()>deadline:
            return "timeout",None
        rows, rhs, src = [],[],[]
        for p,b in pb:
            m = modes.get(p,0)
            dr = (A[p,1-b]-A[p,b])[:-1]
            rows.append(dr); rhs.append(0); src.append((p,b,0))
            if m:
                rows.append(2*dr if m==1 else -2*dr)
                rhs.append(-3*D if m==1 else 3*D)
                src.append((p,b,m))
            cc = cuts[p,b]
            ar = np.array(list(cc),dtype=np.int64)
            if m==2:
                ar -= 52*dr
            rows.extend(ar)
            rhs.extend(r+(130 if m==1 else 208)*D for r in cc.values())
            src.extend([(p,b,m)]*len(cc))
        H,rr = np.array(rows,dtype=np.int64),np.array(rhs,dtype=np.int64)
        L=linprog(np.zeros(16),A_ub=H,b_ub=rr/D,bounds=(None,None),method="highs")
        stats["LP"]+=1
        if L.status==2:
            ids=exact_conflict(H,rr)
            stats["Farkas"]+=1
            return "conflict",{src[i] for i in ids}
        assert L.success,L.message
        h=np.r_[L.x,0.]
        added=False
        worst,best=1e-6,None
        for p,b in pb:
            d=(A[p,1-b]-A[p,b])@h
            x=(C[p]-A[p,b])@h
            ks=(D*x[:,None]*K+B).argmax(axis=1)
            lower=3*(ks@x+B[ks].sum()/D)
            m=modes.get(p,0)
            cap=130 if m==1 else (208+52*d if m==2 else 208)
            if lower>cap+1e-7:
                added |= add(p,b,ks)
            if not m:
                deficit=lower-max(130,208+52*d)
                if deficit>worst:
                    worst,best=deficit,(p,b,ks)
        if not added:
            if best is None:
                return "point",h
            p,b,ks=best
            add(p,b,ks)
            return "split",(p,b)

def decide(pb, modes, refine, deadline):
    typ,data=solve(pb,modes,deadline)
    if typ!="split" or not refine:
        return typ,data
    p,b=data
    stats["splits"]+=1
    union=set()
    for m in (1,2):
        modes[p]=m
        t,x=decide(pb,modes,True,deadline)
        del modes[p]
        if t!="conflict":
            return t,x
        if (p,b,m) not in x:
            return t,x
        union |= x-{(p,b,m)}
    union.add((p,b,0))
    return "conflict",union

masks=np.arange(N,dtype=np.int32)
seen=np.zeros(N,bool)
reps=[]
for m in range(N):
    if not seen[m]:
        reps.append(m)
        for k in range(n):
            seen[rot(m,k)]=seen[rot(F^rev(m),k)]=True
reps.sort(key=lambda m:(abs(2*m.bit_count()-n),m))
remaining=[]
for t in range(2):
    start=monotonic()
    live=np.ones(N,bool)
    def block(conf):
        U=sum(1<<(p%17) for p in {p for p,b,mode in conf})
        V=U&m
        for u,v in ((U,V),(rev(U),rev(U^V))):
            for k in range(n):
                live[:] &= ((masks&rot(u,k))!=rot(v,k))
    for refine in (False,True):
        points=0
        for m in reps:
            if not live[m]:
                continue
            pb=[(17*t+p,(m>>p)&1) for p in range(n)]
            typ,data=decide(pb,{},refine,start+111)
            if typ=="timeout":
                break
            if typ=="conflict":
                block(data)
            else:
                points+=1
                if refine and points==1:
                    print("refined survivor",t,m,"log masses",np.round(data,4).tolist(),flush=True)
        print("type",t,"refined",refine,"surviving masks",int(live.sum()),
              "surviving reps",sum(live[m] for m in reps),"feasible visited",points,
              "stats",dict(stats),"elapsed",round(monotonic()-start,1),flush=True)
    rr=[m for m in reps if live[m]]
    print("remaining representatives type",t,rr,flush=True)
    remaining.append(rr)
    if not rr:
        print("UNIVERSAL with type",t,"alone, including boundary by continuity.",flush=True)
        break

if len(remaining)==2 and all(remaining):
    sec=sorted({rot(z,k) for m in remaining[1] for z in (m,F^rev(m)) for k in range(n)})
    second=np.array(sec,dtype=np.int32)
    pending=[]
    for m in remaining[0]:
        R=np.full(len(second),F,dtype=np.int32)
        for _ in range(n):
            R &= ((m&rot(R,-4)) | rot((F^m)&R,4) |
                  (second&rot(R,-7)) | rot((F^second)&R,7))
        pending.extend((m,int(s)) for s in second[R==0])
    print("joint pairs still requiring a check:",len(pending),flush=True)
    if len(pending)<=100:
        print("pairs",pending,flush=True)
    if not pending:
        print("UNIVERSAL: no consistent joint orientation remains.",flush=True)
```
