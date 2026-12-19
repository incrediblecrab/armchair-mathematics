```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import numpy as np
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from time import monotonic
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Keep the magnitudes, not just the signs, of the log gaps. If a
# partition fails and a is its larger internal log product, then
# 3 sum_e exp(c_e-a) < 26. Use rational polyhedral outer bounds on
# this convex constraint for each of the two possible orientations.
n, N, D = 17, 1 << 17, 2048
mask = N-1
eye = np.eye(n, dtype=np.int64)
def rot(x,k):
    k %= n
    return ((x << k) & mask) | (x >> (n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)

# 8D exp(x) >= D*k*x + B[k]. The tangent at exp(x)=k/8
# has intercept D*k*(1-log(k/8)); round it DOWN using rational
# upper bounds on log from the atanh series and a geometric tail.
B = [0]
for k in range(1,97):
    z = F(k-8,k+8)
    power, L = z, F(0)
    for j in range(48):
        L += 2*power/(2*j+1)
        power *= z*z
    if z>0:
        L += 2*power/(97*(1-z*z))
    B.append((D*k*(1-L))//1)
B = np.array(B,dtype=np.int64)
K = np.arange(len(B))
T = 26*8*D
C, A = [], []
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        block = np.roll(np.repeat(range(5),lens),s)
        C.append([eye[i]+eye[j] for i,j in combinations(range(n),2)
                  if min(j-i,n-j+i)<=2 and block[i]!=block[j]])
        A.append([eye[(s+t)%n]+eye[(s+t+3)%n] for t in (0,step)])
C,A = np.array(C),np.array(A)
cuts = {(p,b):{} for p in range(34) for b in (0,1)}
def add(p,b,ks):
    row = tuple(3*(ks @ (C[p]-A[p,b]))[:-1])
    rhs = int(T-3*B[ks].sum())
    if rhs < cuts[p,b].get(row,10**18):
        cuts[p,b][row] = rhs
        return True
    return False
for p,b in cuts:
    add(p,b,np.full(15,8))

def exact_conflict(H,rhs):
    # The objective selects an extreme nonnegative dependence of the
    # row normals. Only its support is taken from floating point.
    DLP = linprog(rhs/(8*D), A_eq=np.vstack((H.T,np.ones(len(H)))),
                  b_eq=[0]*16+[1],bounds=(0,None),method="highs")
    assert DLP.success and DLP.fun < 0, DLP.message
    for tol in (1e-10,1e-13,0):
        ids = np.flatnonzero(DLP.x>tol)
        M = DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        basis = M.nullspace().to_Matrix()
        for row in basis.tolist():
            z = [int(x) for x in row]
            if max(z)<=0:
                z = [-x for x in z]
            if min(z)>=0 and sum(x*int(rhs[i]) for i,x in zip(ids,z))<0:
                assert all(x==0 for x in np.array(z,dtype=object) @ H[ids])
                return [int(i) for i,x in zip(ids,z) if x]
    raise ArithmeticError("unverified conflict")

calls = 0
def check(pb):
    global calls
    while True:
        rows, rhs, src = [],[],[]
        for p,b in pb:
            rows.append((A[p,1-b]-A[p,b])[:-1]); rhs.append(0); src.append((p,b))
            for row,r in cuts[p,b].items():
                rows.append(row); rhs.append(r); src.append((p,b))
        H, rr = np.array(rows,dtype=np.int64),np.array(rhs,dtype=np.int64)
        # X_i = log(w_i); all rows annihilate constants, so X_16=0.
        L = linprog(np.zeros(16),A_ub=H,b_ub=rr/D,bounds=(None,None),method="highs")
        calls += 1
        if L.status==2:
            return {src[i] for i in exact_conflict(H,rr)},None
        assert L.success,L.message
        h = np.r_[L.x,0.]
        added = False
        for p,b in pb:
            x = (C[p]-A[p,b])@h
            ks = (D*x[:,None]*K+B).argmax(axis=1)
            if 3*(D*(ks@x)+B[ks].sum())>T+1e-5:
                added |= add(p,b,ks)
        if not added:
            return None,h

masks = np.arange(N,dtype=np.int32)
seen = np.zeros(N,bool)
reps = []
for m in range(N):
    if not seen[m]:
        reps.append(m)
        for k in range(n):
            seen[rot(m,k)]=seen[rot(mask^rev(m),k)]=True
reps.sort(key=lambda m:(abs(2*m.bit_count()-n),m))
begin = monotonic()
surv = []
for t in range(2):
    live = np.ones(N,bool)
    hist = Counter()
    escaped = 0
    for m in reps:
        if not live[m]:
            continue
        if monotonic()-begin>190:
            break
        conf,h = check([(17*t+p,(m>>p)&1) for p in range(n)])
        if conf is None:
            escaped += 1
            if escaped==1:
                print("first single-type outer-bound survivor",t,m,
                      np.round(h,3).tolist(),flush=True)
            continue
        U = sum(1<<(p%17) for p,b in conf)
        V = m&U
        hist[len(conf)] += 1
        for u,v in ((U,V),(rev(U),rev(U^V))):
            for k in range(n):
                live &= ((masks & rot(u,k)) != rot(v,k))
    surv.append(live)
    print("step",(4,7)[t],"unruled masks",int(live.sum()),
          "unruled reps",sum(live[m] for m in reps),"feasible LPs",escaped,
          "exact conflict sizes",dict(hist),"calls",calls,
          "elapsed",round(monotonic()-begin,1),flush=True)
    if not live.any():
        print("UNIVERSAL with this type alone: some 3C >= 26 max(I1,I2) >= 13I.")
        break

if len(surv)==2 and all(v.any() for v in surv):
    first = [m for m in reps if surv[0][m]]
    second = masks[surv[1]]
    pending = {}
    for m in first:
        R = np.full(len(second),mask,dtype=np.int32)
        for _ in range(n):
            R &= ((m & rot(R,-4)) | rot((mask^m)&R,4) |
                  (second & rot(R,-7)) | rot((mask^second)&R,7))
        pending[m] = second[R==0]
    total = sum(map(len,pending.values()))
    print("joint pairs after acyclicity filter",total,flush=True)
    done = 0
    while total and monotonic()-begin<250:
        m = min((m for m in first if len(pending[m])),key=lambda m:len(pending[m]))
        bmask = int(pending[m][len(pending[m])//2])
        conf,h = check([(p,((m if p<17 else bmask)>>(p%17))&1) for p in range(34)])
        if conf is None:
            print("joint outer-bound survivor",m,bmask,"log masses",h.tolist(),flush=True)
            ec = [[np.flatnonzero(e).tolist() for e in cc] for cc in C]
            ei = [[np.flatnonzero(e).tolist() for e in aa] for aa in A]
            # Integer replay of actual quadratics, not tangent slacks.
            from decimal import Decimal, localcontext
            with localcontext() as ctx:
                ctx.prec=70
                if max(h)-min(h)<2500:
                    w = [int((Decimal(str(float(x-min(h)))).exp()*10**8)
                             .to_integral_value()) for x in h]
                    cv=[sum(w[i]*w[j] for i,j in es) for es in ec]
                    iv=[sum(w[i]*w[j] for i,j in es) for es in ei]
                    print("exact max C/I",max(F(c,i) for c,i in zip(cv,iv)),
                          "max(3C-13I)",max(3*c-13*i for c,i in zip(cv,iv)),flush=True)
                    if all(3*c<13*i for c,i in zip(cv,iv)):
                        print("actual partition failure, integer cell sizes",w,flush=True)
            break
        U = [sum(1<<(p%17) for p,b in conf if p//17==t) for t in range(2)]
        V = [U[0]&m,U[1]&bmask]
        cls = []
        for refl in (False,True):
            us=[rot(rev(u),-2-step) for u,step in zip(U,(4,7))] if refl else U
            vs=[rot(rev(u^v),-2-step) for u,v,step in zip(U,V,(4,7))] if refl else V
            for k in range(n):
                cls.append(tuple(rot(x,k) for x in (us[0],vs[0],us[1],vs[1])))
        before=total
        for f in first:
            a = pending[f]
            for u,v,u2,v2 in cls:
                if len(a) and f&u==v:
                    a=a[(a&u2)!=v2]
            total-=len(pending[f])-len(a)
            pending[f]=a
        assert total<before
        done+=1
    print("joint remaining",total,"verified joint clashes",done,"calls",calls,flush=True)
    if not total:
        print("UNIVERSAL for both types together, including zero masses by continuity.")
```
