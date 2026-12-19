```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
import sympy as sp

n = 17
F = (1 << n) - 1
steps = (4, 7)
def rot(x, k):
    k %= n
    return ((x << k) & F) | (x >> (n-k))
def rev(x):
    return int(format(int(x), "017b")[::-1], 2)
E = np.eye(n, dtype=np.int64)
C, A = [], []
for step, lens in zip(steps, ((4,4,3,3,3),(4,3,4,3,3))):
    for s in range(n):
        block = np.roll(np.repeat(range(5), lens), s)
        C.append([E[i]+E[j] for i,j in combinations(range(n),2)
                  if min(j-i,n-j+i)<=2 and block[i]!=block[j]])
        A.append([E[(s+t)%n]+E[(s+t+3)%n] for t in (0,step)])
C, A = np.array(C), np.array(A)
cuts = {(p,b):{tuple(C[p].sum(axis=0)-15*A[p,b])}
        for p in range(34) for b in (0,1)}
calls = 0

def check(pbits):
    global calls
    while True:
        rows, rhs, src = [], [], []
        for p,b in pbits:
            rows.append(A[p,1-b]-A[p,b]); rhs.append(0); src.append((p,b))
            for r in cuts[p,b]:
                rows.append(r); rhs.append(-1); src.append((p,b))
        H = np.array(rows)[:,:-1]
        rhs = np.array(rhs)
        L = linprog(np.zeros(16),A_ub=H,b_ub=rhs,bounds=(None,None),method="highs")
        calls += 1
        if L.status == 2:
            D = np.vstack((H.T,rhs))
            G = linprog(np.ones(len(rhs)),A_eq=D,b_eq=[0]*16+[-1],
                        bounds=(0,None),method="highs")
            assert G.success
            ids = np.flatnonzero(G.x>1e-10)
            for cap in (1000,1000000):
                fr = [Fraction(float(t)).limit_denominator(cap) for t in G.x[ids]]
                den = lcm(*(x.denominator for x in fr))
                z = [int(x*den) for x in fr]
                if (all(t==0 for t in np.array(z,dtype=object) @ H[ids])
                    and sum(t*int(rhs[i]) for t,i in zip(z,ids))<0):
                    break
            else:
                y,par = sp.Matrix(D[:,ids].tolist()).gauss_jordan_solve(sp.Matrix([0]*16+[-1]))
                z = list(y.xreplace({p:0 for p in par}))
                assert min(z)>=0
            return {src[i] for i,t in zip(ids,z) if t}, None
        assert L.success,L.message
        h = np.r_[L.x,0.]
        added = False
        for p,b in pbits:
            vals = C[p] @ h
            top = np.argpartition(vals,-9)[-9:]
            row = C[p,top].sum(axis=0)-9*A[p,b]
            if row@h > -0.99999 and tuple(row) not in cuts[p,b]:
                cuts[p,b].add(tuple(row)); added=True
        if not added:
            for scale in (10,1000,1000000):
                hi = np.rint(scale*h).astype(np.int64)
                pp = [p for p,b in pbits]
                gap = np.sort(C[pp]@hi,axis=1)[:,-9:].sum(axis=1)-9*(A[pp]@hi).max(axis=1)
                if gap.max()<0:
                    return None,hi
            raise RuntimeError("unverified relaxation escape")

masks = np.arange(1<<n,dtype=np.int32)
seen = np.zeros(len(masks),bool)
reps = []
for m in range(1<<n):
    if not seen[m]:
        reps.append(m)
        for k in range(n):
            seen[rot(m,k)]=seen[rot(F^rev(m),k)]=True
reps.sort(key=lambda m:(abs(2*m.bit_count()-n),m))
surv = []
begin = monotonic()
for t in range(2):
    live = np.ones(len(masks),bool)
    for m in reps:
        if not live[m]:
            continue
        conf,h = check([(17*t+p,(m>>p)&1) for p in range(n)])
        if conf is None:
            continue
        U = sum(1<<(p%17) for p,b in conf)
        V = m&U
        for u,v in ((U,V),(rev(U),rev(U^V))):
            for k in range(n):
                live &= ((masks & rot(u,k)) != rot(v,k))
    surv.append(live)
    print("single-type survivors",steps[t],int(live.sum()),
          "LP calls so far",calls,flush=True)

# Choose one first-type representative. Generate all second-type survivors
# simultaneously, keeping only acyclic joint orientations. Equal internal
# products can be tie-broken by any total order, so this loses no witness.
first = [m for m in reps if surv[0][m]]
second = masks[surv[1]]
pending = {}
for m in first:
    R = np.full(len(second), F, dtype=np.int32)
    for _ in range(n):
        out = ((m & rot(R,-4)) | rot((F^m)&R,4) |
               (second & rot(R,-7)) | rot((F^second)&R,7))
        R &= out
    pending[m] = second[R==0]
total = sum(map(len,pending.values()))
print("joint pairs before/after acyclicity filter:",len(first)*len(second),total,
      "nonempty first representatives",sum(bool(len(v)) for v in pending.values()),
      "elapsed",round(monotonic()-begin,1),flush=True)

# A clash typically uses only a few of the bits of each type. Apply every
# exactly verified Farkas clash across all still pending symmetry classes.
done = 0
rng = np.random.default_rng(1705)
while total and monotonic()-begin < 235:
    m = min((m for m in first if len(pending[m])),key=lambda m:len(pending[m]))
    bmask = int(rng.choice(pending[m]))
    conf,h = check([(p,((m if p<17 else bmask)>>(p%17))&1) for p in range(34)])
    if conf is None:
        print("EXACT JOINT TOP-NINE ESCAPE",h.tolist(), "orientation masks",m,bmask,flush=True)
        from fractions import Fraction
        ucs = [[np.flatnonzero(e).tolist() for e in cc] for cc in C]
        uis = [[np.flatnonzero(e).tolist() for e in aa] for aa in A]
        v = [int(t-h.min()) for t in h]
        for K in (1,2,4,8,16,32,64,128,256):
            w = [1<<((K*x+max(v)//2)//max(v)) for x in v]
            cv = [sum(w[i]*w[j] for i,j in cc) for cc in ucs]
            iv = [sum(w[i]*w[j] for i,j in aa) for aa in uis]
            ratio = max(Fraction(x,y) for x,y in zip(cv,iv))
            print("exponent span",K,"floor(1000 max C/I)",1000*ratio//1,
                  "all actual scores negative",3*ratio<13,flush=True)
            if 3*ratio<13:
                print("integer partition failure",w,flush=True)
                break
        break
    U = [sum(1<<(p%17) for p,b in conf if p//17==t) for t in range(2)]
    V = [U[0]&m,U[1]&bmask]
    cls = []
    for refl in (False,True):
        us = [rot(rev(u),-2-step) for u,step in zip(U,steps)] if refl else U
        vs = [rot(rev(u^v),-2-step) for u,v,step in zip(U,V,steps)] if refl else V
        for k in range(n):
            cls.append(tuple(rot(x,k) for x in (us[0],vs[0],us[1],vs[1])))
    before = total
    for f in first:
        a = pending[f]
        if len(a):
            for u,v,u2,v2 in cls:
                if f&u==v:
                    a = a[(a&u2)!=v2]
            total -= len(pending[f])-len(a)
            pending[f] = a
    assert total < before
    done += 1
    if done in (1,10,100,1000) or not total:
        print("joint Farkas clashes",done,"remaining",total,flush=True)
print("remaining pairs",total,"joint clashes used",done,"LP calls",calls,
      "elapsed",round(monotonic()-begin,1),flush=True)
if not total:
    print("UNIVERSAL: every positive mass vector has a placement with top-nine",
          "cross-product GM >= both internal products; continuity gives the closed simplex.")
```
