```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, hashlib
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp

# A stationary row certificate that remains meaningful as w_i -> 0.
# x_i=sqrt(W) a_i, p=x_i' P_+ x_i. On [-1/2,2/3] the polynomial
# g(t)=(1+2t-3t^2)^2 majorizes 1_{t>0}, and is EXACT at -1/3 and
# 2/3. At zero its value 1 allows every possible limiting projector
# on the kernel. Thus p <= ||(I+2S-3S^2)x_i||^2 on every actual core.
t=sp.symbols("t")
g=(1+2*t-3*t*t)**2
assert sp.factor(g-1)==t*(3*t-2)*(3*t**2-2*t-2)
assert [g.subs(t,v) for v in (-sp.Rational(1,3),0,sp.Rational(2,3))]==[0,1,1]

reps=[8761731442096,4346439257856,6571249433008,8778810904320,
      6575523036033,14282728009504,15392390626048,17041120524384,
      17591932671648,23036054259120,28531442498304,2184904627632,
      4385001876236,4385010472608,4387267024468,6558396442272,
      7126317914032,7683544307360,8770271172256,8774532585120,
      8778793997984,8778802699936,8783055410848,10956301846840,
      17441643420320,27442550840992,27442616925344,27442651265696,
      27993484775180,27996605851296,28548622101248,35119720213248]
def adj(g):
    return [sum(((g>>(max(i,j)*(max(i,j)-1)//2+min(i,j)))&1)<<j
                for j in range(10) if j!=i) for i in range(10)]
def mat(rows):
    return np.array([[(v>>j)&1 for j in range(len(rows))] for v in rows],dtype=int)
def quotient(rows):
    r=[rows.index(v) for v in dict.fromkeys(rows)]
    return [sum(((rows[i]>>j)&1)<<k for k,j in enumerate(r)) for i in r]
def vertices(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
hist=Counter(); chk=hashlib.sha256(); first=None
for gid in reps:
    a=quotient(adj(gid));n=len(a);total=0
    for m in range(1,1<<n):
        parts=sorted(set(m&~a[i] for i in vertices(m)))
        if len(parts)!=3 or sum(p.bit_count() for p in parts)!=m.bit_count():continue
        if any(p&q for p,q in itertools.combinations(parts,2)):continue
        # The completion restricted to m is exactly complete tripartite.
        # With positive masses totaling 1/3 in each part, a row of any
        # subgraph sees at most two parts. Writing their neighbor masses as
        # u,v gives the polynomial upper bound
        #   d+d^2-3(u^2+v^2) <= d-d^2/2,  d=u+v<=2/3.
        # Hence a missing positive cell in a second part is a strict defect,
        # valid for EVERY splitting of those three part masses.
        assert all(any(not(a[i]&p) for p in parts) for i in range(n))
        defects=[i for i in range(n) if sum((a[i]&p)==p for p in parts)<2]
        assert defects and not any(m>>i&1 for i in defects)
        # Exact polynomial check at unequal within-part weights; verify the
        # formula row-by-row against the polynomial of the adjacency matrix.
        bs=[F(0)]*n
        for p in parts:
            den=3*sum(j+1 for j in vertices(p))
            for j in vertices(p):bs[j]=F(j+1,den)
        # Common denominator of b. Avoid symbolic square roots:
        # g-row = sum_j b_j (a_ij +2(AB a_i)_j-3((AB)^2 a_i)_j)^2.
        import math
        L=math.lcm(*(x.denominator for x in bs))
        b=np.array([int(x*L) for x in bs],dtype=object)
        A=mat(a).astype(object);M=A*b
        Y=L**2*A+2*L*M@A-3*M@M@A
        nums=b@(Y*Y)
        for i in range(n):
            uv=[sum((bs[j] for j in vertices(a[i]&p)),F(0)) for p in parts]
            d=sum(uv)
            val=d+d*d-3*sum(q*q for q in uv)
            assert F(int(nums[i]),L**5)==val<=d-d*d/2
            assert (val<F(4,9))==(i in defects)
        row=(gid,m,*parts,min(defects))
        chk.update(repr(row).encode()+b"\n")
        if first is None:first=(row,bs,F(int(nums[min(defects)]),L**5))
        hist[(n,m.bit_count())]+=1;total+=1
    assert total>0
print("tripartite boundary supports",sum(hist.values()),"by (quotient order,support size)",
      sorted(hist.items()),"sha256",chk.hexdigest(),"first",first,flush=True)

# Use the actual surviving lift profiles as integer search seeds, not as
# evidence of a crossing. Optimize actual one-vertex rewirings at fixed
# weights, evaluating every legal replacement (including both additions
# and deletions), and keep the best NONMAXIMAL graph seen. Exact final
# upper via integer PSD Gram; a numerical crossing instead requires an
# exact lower witness in the weighted cell coordinates.
seeds=[
(35132764323840,[19,6,2,220,6,40,32,145,212,319]),
(4346439257856,[258,1,8,12,77,258,182,34,21,150]),
(4385010472608,[41,34,213,43,104,145,25,146,93,156]),
(28546486977968,[108,115,9,40,135,33,13,126,136,284]),
(29626583478016,[163,58,45,2,105,259,230,5,36,97]),
(17041120524384,[171,27,1,135,1,1,1,332,332,1]),
(30634833351840,[111,1,1,111,1,1,1,111,333,333])]
def gid(A):
    return sum(int(A[i,j])<<(j*(j-1)//2+i) for j in range(10) for i in range(j))
bits=np.array([[(m>>j)&1 for j in range(10)] for m in range(1024)],dtype=np.int64)
def legal(A,i):
    valid=(bits[:,i]==0)
    for j,k,l in itertools.combinations([v for v in range(10) if v!=i],3):
        if A[j,k]*A[j,l]*A[k,l]:valid&=~(bits[:,j]*bits[:,k]*bits[:,l]).astype(bool)
    return bits[valid]
def addable(A):
    for i,j in itertools.combinations(range(10),2):
        if A[i,j]:continue
        q=np.flatnonzero(A[i]*A[j])
        if not A[np.ix_(q,q)].any():return (i,j)
    return None
def upperlower(A,b):
    # For B=diag(sqrt(b)) A diag(sqrt(b)), test PSD matrices congruent
    # to zz' in the b-coordinates; everything after rounding is integer.
    s=np.sqrt(b);S=s[:,None]*A*s;ev,V=np.linalg.eigh(S);L=2048
    Z=np.rint(L*(V*np.sqrt(np.maximum(-ev,0)))/s[:,None]).astype(object)
    Z=np.array(Z,dtype=np.int64).astype(object);C=Z@Z.T
    bb=np.outer(b.astype(object),b.astype(object));n=int(sum(b))
    up=F(int(np.sum(bb*(L*L*A+C)**2)),L**4*n*n)
    Z=np.rint(L*(V*np.sqrt(np.maximum(ev,0)))/s[:,None]).astype(np.int64).astype(object)
    C=Z@Z.T;tr=int(np.sum(bb*A*C));sq=int(np.sum(bb*C*C))
    lo=F(tr*tr,sq*n*n) if tr>0 else F(0)
    return lo,up,Z
best=None;tested=0
for start,b0 in seeds:
    b=np.array(b0,dtype=np.int64);s=np.sqrt(b)
    A=mat(adj(start));n=int(sum(b));best_non=None
    for step in range(6):
        opt=(-1,None);curr=np.linalg.eigvalsh(s[:,None]*A*s)
        cur=float(np.maximum(curr,0)@np.maximum(curr,0))
        for i in range(10):
            T=legal(A,i);S=np.broadcast_to(s[:,None]*A*s,(len(T),10,10)).copy()
            S[:,i,:]=S[:,:,i]=T*(s[i]*s)
            ev=np.linalg.eigvalsh(S);vals=np.sum(np.maximum(ev,0)**2,axis=1)
            tested+=len(T)
            for k in np.argsort(-vals):
                B=A.copy();B[i,:]=B[:,i]=T[k]
                if vals[k]>opt[0]:opt=(float(vals[k]),B.copy())
                if (best_non is None or vals[k]>best_non[0]) and addable(B) is not None:
                    best_non=(float(vals[k]),B.copy());break
                if best_non is not None and vals[k]<=best_non[0]:break
        if opt[0]<=cur+1e-8:break
        A=opt[1]
    val,B=best_non;lo,up,Z=upperlower(B,b)
    # Check omega from scratch; this is a ten-cell independent blow-up.
    chi=max(len(q) for k in range(1,11) for q in itertools.combinations(range(10),k)
            if all(B[i,j] for i,j in itertools.combinations(q,2)))
    assert chi==3 and addable(B) is not None
    if lo>F(4,9):print("COUNTEREXAMPLE",gid(B),b.tolist(),chi,lo,Z.tolist(),flush=True)
    print("seed",start,"best actual nonmaximal",gid(B),"integer masses",b.tolist(),
          "exact p interval",lo,up,"below threshold",up<F(4,9),flush=True)
    if best is None or lo>best[0]:best=(lo,up,gid(B),b.tolist())
print("actual legal neighborhoods scored",tested,"best",best,flush=True)
```
