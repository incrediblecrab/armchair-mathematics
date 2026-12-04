```python
from math import comb
from itertools import product, permutations, combinations
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# Three nonempty tag fibers after forbidding 00. Compress unions of
# whole fiber-ranks together: their actual selected populations give a
# lower bound on the number of DISTINCT shattered probes in the shifted
# union. A probe that can only get a full or empty witness from an anchor
# in that union can be charged to the global anchored-shattered count.
def bits(X): return sum(1<<x for x in X)
def elems(B):
    while B:
        b=B&-B;B-=b
        yield b.bit_length()-1
def typ(s):return s>>7,(s&127).bit_count()
classes=[(t,k) for t in range(4) for k in range(8)]
idc={g:i for i,g in enumerate(classes)}
groups=[bits(s for s in range(512) if typ(s)==g) for g in classes]
M=[bits(s for s in range(512) if s>>i&1) for i in range(9)]
def shift(B,i):
    a=1<<i
    moving=B&M[i]&~(B<<a)
    return (B^moving)|(moving>>a)
def orders(B):
    def go(B,n,t):
        if n==7 and t==3:
            yield B;return
        if n<7:yield from go(shift(B,n),n+1,t)
        if not t&1:yield from go(shift(B,7),n,t|1)
        if not t&2:yield from go(shift(B,8),n,t|2)
    return set(go(B,0,0))
probe=[next(elems(m)) for m in groups]
four=[i for i,s in enumerate(probe) if s.bit_count()==4]
witness={i:[bits(x for x in range(128,512) if x&s==u and x not in (s,511^s))
            for u in (0,s)] for i in four for s in [probe[i]]}

# Variables: expected (actually integer) fiber rank counts, global
# orbit-averaged shattering probabilities and four-anchor probabilities.
nv=96
bounds=[(0,0) if t==0 else (0,comb(7,k)) for t,k in classes]
bounds += [(0,0) if t==3 else (1,1) if probe[i].bit_count()<=2 else (0,1)
           for i,(t,k) in enumerate(classes)]
bounds += [(0,1) if i in four and classes[i][0]!=3 else (0,0) for i in range(32)]
rows=[];rhs=[]
def add(d,b):rows.append(d);rhs.append(b)
for i,s in enumerate(probe):
    for j in range(9):
        if s>>j&1:add({32+i:1,32+idc[typ(s^(1<<j))]:-1},0)
    if i in four:add({64+i:1,32+i:-1},0)
# All chains in a pair of comparable tag-fibers.
for t in (1,2):
    for k in range(8):
        add({**{idc[t,j]:105/comb(7,j) for j in range(k+1)},
             **{idc[3,j]:105/comb(7,j) for j in range(k,8)}},105)
# Clear denominators exactly (105 divisible by 1,7,21,35).
assert all(int(a)==a for d in rows for a in d.values())

support=set()
for rs in product((-1,2,3,4,5),repeat=3):
    K=tuple(idc[t,r] for t,r in enumerate(rs,1) if r!=-1)
    if K:support.add(K)
for r in range(1,9):
    for offset in ((0,0,0),(0,0,1),(0,1,1),(1,0,1)):
        K=tuple(idc[t,r-t.bit_count()+offset[t-1]] for t in (1,2,3)
                if 0<=r-t.bit_count()+offset[t-1]<=7)
        if K:support.add(K)
for t in (1,2,3):
    for lo,hi in combinations(range(9),2):
        support.add(tuple(idc[t,k] for k in range(lo,hi)))
for K in support:
    C=sum(groups[i] for i in K)
    anchored={i for i in four if any(not C&z for z in witness[i])}
    hist={tuple((B&m).bit_count() for m in groups) for B in orders(C)}
    for H in hist:
        d={i:1 for i in K}
        d.update({(64 if i in anchored else 32)+i:-v for i,v in enumerate(H) if v})
        add(d,0)
def matrix(R):
    I=[];J=[];V=[]
    for i,d in enumerate(R):
        for j,v in d.items():I.append(i);J.append(j);V.append(int(v))
    return coo_matrix((np.array(V,dtype=np.int64),(I,J)),shape=(len(R),nv)).tocsr()
A=matrix(rows); b=np.array(rhs,dtype=np.int64)
c=np.zeros(nv,dtype=np.int64)
for i,s in enumerate(probe):
    k=s.bit_count(); n=groups[i].bit_count()
    if k==3:c[32+i]=48*n
    if k==4:c[32+i]=c[64+i]=14*n
lo=np.array([l for l,u in bounds]);hi=np.array([u for l,u in bounds])
def cert(N,t,r,minimum,sz):
    # Test the dominant rank of the densest fiber. Enumerated size>=29
    # maximal containers force either >=24 in a rank or the 15+15 case.
    E=matrix([{i:1 for i in range(8,32)},
              {idc[t,k]:1 for k in range(8)}])
    g=np.array([N,sz],dtype=np.int64)
    l=lo.copy(); h=hi.copy()
    if r==-1:
        h[idc[t,3]]=h[idc[t,4]]=15
        for k in (0,1,2,5,6,7):h[idc[t,k]]=0
    else:l[idc[t,r]]=minimum
    z=linprog(c,A_ub=A,b_ub=b,A_eq=E,b_eq=g,bounds=list(zip(l,h)),method="highs")
    if not z.success:return None
    scale=100000
    y=np.minimum(0,np.rint(z.ineqlin.marginals*scale)).astype(np.int64)
    v=np.rint(z.eqlin.marginals*scale).astype(np.int64)
    red=c*scale-A.T@y-E.T@v
    lb=int(b@y+g@v+np.maximum(red,0)@l+np.minimum(red,0)@h)
    return 756+63*35-84*N-((-lb)//scale)
print("compressed fiber-rank supports / inequalities",len(support),A.shape,flush=True)
for N in (86,89,93,99):
    for t in (1,3):
        data=[]
        for sz in range((N+2)//3,36):
            # For maximal containers of sizes >=29, the largest number
            # outside a dominant rank is 5, except the 15+15 orbit.
            for r in (3,4,-1):
                if r==-1 and sz>30:continue
                minimum=sz-(5 if sz<=30 else 1 if sz<=32 else 0)
                data.append((sz,r,cert(N,t,r,minimum,sz)))
        print("N, densest tag, worst certified margin, nonpositive branches, first",
              N,t,min((z for _,_,z in data if z is not None),default=None),
              sum(z is not None and z<0 for _,_,z in data),
              [v for v in data if v[2] is not None and v[2]<0][:3],flush=True)
```
