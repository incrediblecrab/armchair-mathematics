```python
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd, prod
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import milp, Bounds, LinearConstraint

# Anchor one selected cell on a split. Reindex each half so that both
# anchor cosets are H. This absorbs split parity even for an odd shuffle.
H = set()
pts = [(i,1) for i in range(7)] + [(1,0)]
for a,b,c,d in product(range(7),repeat=4):
    if (a*d-b*c)%7 == 1:
        H.add(tuple(7 if not (v := (c*x+d*y)%7) else
                    ((a*x+b*y)*pow(v,-1,7))%7 for x,y in pts))
cos, reps = {}, []
for p in permutations(range(8)):
    if p not in cos:
        i = len(reps)
        reps.append(p)
        for h in H:
            cos[tuple(h[x] for x in p)] = i
N = len(reps)
assert N==240 and len(cos)==40320
A = np.zeros((N,N),dtype=np.int64)
for i,p in enumerate(reps):
    for x,y in combinations(range(8),2):
        t=list(p)
        t[x],t[y]=t[y],t[x]
        A[i,cos[tuple(t)]]+=1
assert A.max()==1 and np.array_equal(A,A.T)
As = csr_matrix(A)
spec = (28,4,8,2,-4,-2,-8,-28)
allowed = {
    28:{28}, 4:{4,2,-4,-2,-8}, 8:{8,-4},
    2:{4,2,-4,-2}, -4:{4,8,2,-4,-2},
    -2:{4,2,-4,-2}, -8:{4,-8}, -28:{-28}
}
# Integer zonal vectors: scalar multiples of the central spectral
# projectors applied to the delta function of the identity coset.
Z = {}
for k in spec:
    v=np.eye(1,N,0,dtype=np.int64).ravel()
    for j in spec:
        if j!=k:
            v=As@v-j*v
    assert np.array_equal(As@v,k*v) and v[0]!=0
    v//=gcd(*map(int,v))
    Z[k]=v if v[0]>0 else -v

def signature(i):
    return (int(i==0), int(A[0,i]), *(int(Z[k][i]) for k in spec))
hist=Counter(signature(i) for i in range(N))
sig=sorted(hist, reverse=True)
sz=[hist[h] for h in sig]
print("signature classes: (size, anchor, adjacent, normalized projectors in order",spec,")")
for n,h in zip(sz,sig):
    print(n,h)
m=len(sig)
# x[i,j] counts selected cells whose two cosets have these signatures
# relative to the anchor. Only the anchor is allowed in its row/column.
pairs=[(i,j) for i in range(m) for j in range(m)
       if sig[i][0]==sig[j][0] and sig[i][-1]==sig[j][-1]
       and not(sig[i][1] and sig[j][1])]
U=[min(sz[i],sz[j]) for i,j in pairs]
eq=[]; rhs=[]
def add(v,b):
    v=list(map(int,v))
    g=gcd(*v)
    if g==0:
        assert b==0
        return
    assert b%g==0
    eq.append([x//g for x in v]); rhs.append(b//g)
for i in range(m):
    add([u==i for u,v in pairs],sz[i])
    add([v==i for u,v in pairs],sz[i])
for a,k in enumerate(spec):
    for b,l in enumerate(spec):
        if l not in allowed[k]:
            add([sig[i][2+a]*sig[j][2+b] for i,j in pairs],0)
M=np.array(eq,dtype=np.int64); r=np.array(rhs,dtype=np.int64)
print("anchor intersection-table system:",M.shape,flush=True)
# Check consistency modulo primes by exact elimination; any conflicting
# row gives a directly reproducible necessary-condition obstruction.
for p in (2,3,5,7,11,13,17,19,23,29,31):
    B=np.column_stack((M,r))%p
    t=0
    for j in range(M.shape[1]):
        s=next((i for i in range(t,len(B)) if B[i,j]),None)
        if s is None: continue
        B[[t,s]]=B[[s,t]]
        B[t]=(B[t]*pow(int(B[t,j]),-1,p))%p
        ixs=[i for i in range(len(B)) if i!=t and B[i,j]]
        B[ixs]=(B[ixs]-B[ixs,j,None]*B[t])%p
        t+=1
    bad=any(not row[:-1].any() and row[-1] for row in B)
    print("mod",p,"rank",t,"inconsistent",bad)
    if bad: break
else:
    import sympy as sp
    # Remove dependent equations before requesting a bounded integer table.
    piv=sp.Matrix(np.column_stack((M,r))).T.rref()[1]
    inds=list(piv)
    sol=milp(np.zeros(len(pairs)),integrality=np.ones(len(pairs)),
             bounds=Bounds(np.zeros(len(pairs)),U),
             constraints=LinearConstraint(M[inds],r[inds],r[inds]),
             options={"time_limit":95})
    print("integer table solver:",sol.message)
    if sol.x is not None:
        x=np.rint(sol.x).astype(np.int64)
        print("verified exact integer table:",np.array_equal(M@x,r)
              and bool(np.all(x>=0) and np.all(x<=U)))
        print("nonzero entries (i,j,count):",[(i,j,int(n)) for (i,j),n in zip(pairs,x) if n])
```
