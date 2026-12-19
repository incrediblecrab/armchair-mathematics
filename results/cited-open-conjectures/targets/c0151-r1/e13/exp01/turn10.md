```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Lift only the 51 products at distances 1, 2, 3. Generate exact linear
# AM-GM cuts on these products, conditional on the oriented comparisons.
# Unlike replacing the internal sum by twice its maximum, this keeps
# BOTH internal products with their exact coefficients in all 34 scores.
n, F = 17, (1 << 17)-1
first = [18797,19245,19275,18733]
second_reps = [18797,19245,19277,19301,19813,21323,2861,4699,4811,4953,
               6505,6731,6745,6985,11557,18733,18765,18789,19019,19021,
               2349,2409,4683,4697,4809,4937,6729,18725,4681]
def rot(x,k):
    k %= n
    return ((x<<k)&F) | (x>>(n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
second = np.array(sorted({rot(z,k) for s in second_reps
                          for z in (s,F^rev(s)) for k in range(n)}))
pending = []
for m in first:
    r = np.full(len(second),F)
    for _ in range(n):
        r &= ((m&rot(r,-4)) | rot((F^m)&r,4) |
              (second&rot(r,-7)) | rot((F^second)&r,7))
    pending += [(m,int(s)) for s in second[r==0]]
assert len(pending)==390
edges = [(i,(i+d)%n) for d in (1,2,3) for i in range(n)]
V = np.zeros((51,n),dtype=np.int64)
for j,(a,b) in enumerate(edges):
    V[j,[a,b]] = 1
I = np.eye(51,dtype=np.int64)
Q, O = [], []
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        part = np.roll(np.repeat(range(5),lens),s)
        cross = [k for k,(i,j) in enumerate(edges[:34]) if part[i]!=part[j]]
        a,b = 34+s,34+(s+step)%n
        Q.append(3*I[cross].sum(axis=0)-13*(I[a]+I[b]))
        O.append(I[b]-I[a])
Q,O = np.array(Q),np.array(O)

stats = Counter()
known = {}
def ray(x,D,target):
    ids = np.flatnonzero(x>1e-10)
    for cap in (128,16384,10**7):
        a = [Fraction(float(t)).limit_denominator(cap) for t in x[ids]]
        den = lcm(*(f.denominator for f in a))
        z = np.array([int(f*den) for f in a],dtype=object)
        if min(z)>=0 and all(D[:,ids]@z == den*target):
            return ids,[int(v) for v in z],den
    H = Matrix(D[:,ids].tolist())
    y,par = H.gauss_jordan_solve(Matrix(target.tolist()))
    y = y.xreplace({p:0 for p in par})
    assert min(y)>=0
    den = lcm(*(int(f.q) for f in y))
    return ids,[int(f*den) for f in y],den

def exact_farkas(H,r,norm):
    G = linprog(r/norm,A_eq=np.vstack(((H/norm[:,None]).T,np.ones(len(r)))),
                b_eq=[0]*51+[1],bounds=(0,None),method="highs")
    assert G.success and G.fun<0,G.message
    for tol in (1e-9,1e-13,0):
        ids=np.flatnonzero(G.x>tol)
        M=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for y in M.nullspace().to_Matrix().tolist():
            z=np.array([int(t) for t in y],dtype=object)
            if max(z)<=0:
                z=-z
            if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
                return [int(i) for i,t in zip(ids,z) if t]
    raise ArithmeticError("unverified pruning conflict")

def search(m,s,deadline):
    signs=np.array([1 if (t>>p)&1 else -1 for t in (m,s) for p in range(n)])
    # OO log(w-products) >= 0 expresses the chosen orientations.
    OO=O*signs[:,None]
    lits=[(p+1)*int(signs[p]) for p in range(34)]
    litset=set(lits)
    D=np.column_stack((V.T,-(OO@V).T))
    rows=list(Q)+list(-I)+list(-OO)
    rhs=[-1]*(34+51)+[0]*34
    src=[frozenset()]*(34+51)+[frozenset([t]) for t in lits]
    active=set()
    for (row,dep) in known:
        if dep<=litset:
            rows.append(row); rhs.append(0); src.append(dep); active.add(row)
    for it in range(120):
        if monotonic()>deadline:
            return "timeout",None
        H,r=np.array(rows,dtype=np.int64),np.array(rhs)
        norm=np.maximum(1,np.abs(H).max(axis=1)).astype(float)
        L=linprog(np.ones(51),A_ub=H/norm[:,None],b_ub=r/norm,
                  bounds=(None,None),method="highs")
        stats["lift LPs"]+=1
        if L.status==2:
            ids=exact_farkas(H,r,norm)
            return "conflict",set().union(*(src[i] for i in ids))
        if not L.success:
            return "numerical",L.message
        Y=np.maximum(1,L.x)
        obj=np.r_[np.log(Y),np.zeros(34)]
        added=0
        for i in range(34,51):
            # For gamma,mu >= 0 with V'gamma - (OO V)'mu = V_i,
            # sum gamma=1 automatically. Hence prod Y_j^gamma_j >= Y_i
            # for ACTUAL products. The separation LP proposes gamma only.
            G=linprog(obj,A_eq=D,b_eq=V[i],bounds=(0,None),method="highs")
            stats["AMGM LPs"]+=1
            if not G.success or G.fun>=np.log(Y[i])-1e-7:
                continue
            ids,z,den=ray(G.x,D,V[i])
            jj=[(int(j),t) for j,t in zip(ids,z) if j<51 and t]
            dep=frozenset(lits[j-51] for j,t in zip(ids,z) if j>=51 and t)
            assert sum(t for j,t in jj)==den
            g=gcd(*(t for j,t in jj))
            jj=[(j,t//g) for j,t in jj]
            q=den//g
            if q>2000:
                continue
            # Find rational c_j such that sum c_j Y_j >= scale*Y_i
            # by weighted AM-GM. The integer product below certifies
            # the tangent exactly, independent of exp/log roundoff.
            for scale in (32,512,8192,131072,2**21):
                coeff=[max(1,int(np.ceil(scale*np.exp(G.fun)*t/(q*Y[j]))))
                       for j,t in jj]
                if prod((b*q)**t for b,(j,t) in zip(coeff,jj)) < \
                   prod((scale*t)**t for j,t in jj):
                    continue
                row=np.zeros(51,dtype=np.int64); row[i]=scale
                for b,(j,t) in zip(coeff,jj):
                    row[j]-=b
                if row@Y<=1e-7*scale:
                    continue
                row//=gcd(*(abs(int(t)) for t in row if t))
                key=tuple(map(int,row))
                if key not in active:
                    rows.append(key); rhs.append(0); src.append(dep)
                    known[key,dep]=True; active.add(key); added+=1
                break
        stats["verified AMGM cuts"]+=added
        if not added:
            return "relaxation point",np.round(Y,3).tolist()
    return "iteration limit",None

rng=np.random.default_rng(1710)
rng.shuffle(pending)
start=monotonic()
left=pending[:]
tested=set()
counts=Counter()
while left and monotonic()-start<245:
    pool=[p for p in left if p not in tested]
    if not pool:
        break
    m,s=pool[0]
    tested.add((m,s))
    typ,res=search(m,s,min(start+248,monotonic()+12))
    counts[typ]+=1
    if typ=="conflict":
        U=[sum(1<<((abs(l)-1)%17) for l in res if (abs(l)-1)//17==t)
           for t in range(2)]
        W=[U[0]&m,U[1]&s]
        cls=[]
        for refl in (False,True):
            us=[rot(rev(u),-2-step) for u,step in zip(U,(4,7))] if refl else U
            vs=[rot(rev(u^v),-2-step) for u,v,step in zip(U,W,(4,7))] if refl else W
            for k in range(n):
                cls.append(tuple(rot(x,k) for x in (us[0],vs[0],us[1],vs[1])))
        left=[(a,b) for a,b in left if not any(
            a&u==v and b&i==j for u,v,i,j in cls)]
        assert (m,s) not in left
    if len(tested)<=5 or len(tested)%20==0 or not left:
        print("pair",len(tested),(m,s),typ,"left",len(left),
              "elapsed",round(monotonic()-start,1),"counts",dict(counts),flush=True)
        if typ=="relaxation point" and len(tested)==1:
            print("lifted moments (not masses)",res,flush=True)
print("remaining",len(left),"outcomes",dict(counts),"stats",dict(stats),flush=True)
if len(left)<=100:
    print("remaining pairs",left,flush=True)
if not left:
    print("UNIVERSAL max(3C-13I)>=0; positive masses suffice by continuity.")
```
