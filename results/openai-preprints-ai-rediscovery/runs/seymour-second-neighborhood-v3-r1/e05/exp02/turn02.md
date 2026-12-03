```python
import itertools as it, time
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
import numpy as np
from scipy.optimize import linprog

def signed(A):
    return A - ((A @ A > 0) & (A == 0) & ~np.eye(len(A), dtype=bool)).astype(int)

def clear(x):
    q = [Fraction(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(t.denominator for t in q))
    a = [int(t*d) for t in q]
    g = reduce(gcd, a, 0) or 1
    return np.array([t//g for t in a], dtype=object)

def op(A,h,T):
    n = len(A)
    if T is None:
        I = np.array([i for i in range(n) if i != h])
        return I, signed(A[np.ix_(I,I)])
    B = A.copy()
    B[list(T),h] = 0
    return np.arange(n), signed(B)

# All residual coordinates except h are automatically nonpositive.
# Minimize just h on the unit-mass slice, with an independent y for
# each operation (for a single head the pooled optimum is their minimum).
def classify(A,M,h,T):
    I,N = op(A,h,T)
    c = M[I,h]
    lp = linprog(c,A_ub=N.T,b_ub=np.zeros(N.shape[1]),
                 A_eq=np.ones((1,len(I))),b_eq=[1],bounds=(0,None),method="highs")
    if not lp.success:
        return "unknown", None
    y = clear(lp.x)
    if min(y)<0 or not sum(y) or max(y @ N)>0:
        return "unknown", None
    if y @ c <= 0:
        Y=np.zeros(len(A),dtype=object)
        Y[I]=y
        assert max(Y@M)<=0
        return "glue",Y.tolist()
    # Exact LP lower bound: for some t>0 and z>=0, t*c+N*z >= 1.
    # This proves STRICT positivity for every nonzero dual of this operation.
    f = linprog(np.ones(1+N.shape[1]),A_ub=-np.column_stack((c,N)),
                b_ub=-np.ones(len(I)),bounds=(0,None),method="highs")
    if f.success:
        cert=clear(f.x)
        if cert[0]>0 and min(cert)>=0 and min(cert[0]*c+N@cert[1:])>0:
            return "separated",cert.tolist()
    return "unknown",None

rng=np.random.default_rng(20261203)
end=time.monotonic()+210
stats=dict(graphs=0,heads=0,del_separated=0,singles_separated=0,joint_pairs=0)
example=None
while time.monotonic()<end and not example:
    n=int(rng.integers(6,12))
    p=rng.uniform(.45,.99)
    U=np.triu(rng.random((n,n))<p,1)
    D=U & (rng.random((n,n))<.5)
    A=(D | (U & ~D).T).astype(int)
    reach=np.eye(n,dtype=bool) | (A>0)
    for k in range(n):
        reach |= reach[:,k,None] & reach[k,None,:]
    if not np.all(reach): continue
    M=signed(A)
    stats["graphs"]+=1
    for h in rng.permutation(n):
        preds=list(map(int,np.flatnonzero(A[:,h])))
        # Identify actual joint-only exterior losses by comparing all three
        # exact matrices; do not infer a paired residual by addition.
        pairs=[]
        for a,b in it.combinations(preds,2):
            ext=[i for i in range(n) if M[i,h]==-1 and A[i,a] and A[i,b]
                 and A[i]@A[:,h]==2]
            if ext: pairs.append((a,b,ext))
        if not pairs: continue
        stats["heads"]+=1
        status,d=classify(A,M,h,None)
        if status!="separated": continue
        stats["del_separated"]+=1
        singles={}
        for a in preds:
            status,s=classify(A,M,h,(a,))
            if status!="separated": break
            singles[a]=s
        else:
            stats["singles_separated"]+=1
            for a,b,ext in pairs:
                stats["joint_pairs"]+=1
                status,y=classify(A,M,h,(a,b))
                if status!="glue": continue
                I,N=op(A,h,(a,b))
                for i in ext:
                    assert N[i,h]==0 and all(op(A,h,(v,))[1][i,h]==-1 for v in (a,b))
                example=dict(F=[list(map(int,np.flatnonzero(row))) for row in A],
                             head=int(h),pair=(a,b),joint=ext,dual=y,
                             residual=list(y@M),pruned_residual=list(y@N),
                             deletion_separator=d,singleton_separators=singles)
                break
        if example: break
print(stats)
print(example)
```
