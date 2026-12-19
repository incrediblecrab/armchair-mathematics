```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import factorial
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In a rooted rank container C, any completion B has down_pi(B)
# contained in down_pi(C) AND in Sh(B), for every shift order pi.
# Use all orders, not just the numerical bound |Sh(B)| >= |B|.
# Also an unanchored shattered four-probe in a rank-5 container
# must have an empty-trace witness among the forced off-rank members.
def bits(A): return sum(1<<x for x in A)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
V=range(128,512)
masks=[bits(x for x in range(512) if x>>i&1) for i in range(9)]
def shift(B,i):
    step=1<<i
    moving=B&masks[i]&~(B<<step)
    return (B^moving)|(moving>>step)

def test(f,r):
    F=1<<f
    L=bits(x for x in V if x.bit_count()==r and x&f not in (x,f))
    C=F|L
    # Ground-set permutations within each of these blocks preserve C.
    blocks=[b for b in (127&f,127&~f,128,256) if b]
    typ=lambda s:tuple((s&b).bit_count() for b in blocks)
    types={}
    for s in range(512):types.setdefault(typ(s),[]).append(s)
    groups=list(types.values()); mult=[len(g) for g in groups]
    ix={s:i for i,g in enumerate(groups) for s in g}
    gm=[bits(g) for g in groups]
    rows={}
    def add(d,b):
        key=tuple(sorted((i,x) for i,x in d.items() if x))
        rows[key]=min(b,rows.get(key,b))
    # Shattering is a downset. Add the exact support restrictions from C.
    bounds=[]
    for i,g in enumerate(groups):
        s=g[0]
        shattered=len({x&s for x in elems(C)})==1<<s.bit_count()
        bounds.append((1 if s.bit_count()<=1 else 0,int(shattered)))
        for j in range(9):
            if s>>j&1:add({i:1,ix[s^(1<<j)]:-1},0)
    # A missing pair is already specified, all remaining pairs shattered.
    for i,g in enumerate(groups):
        if g[0].bit_count()==2:bounds[i]=(int(g[0]!=384),)*2
    orders=[]
    def visit(B,rem):
        if not any(rem):
            orders.append(B);return
        for i,b in enumerate(rem):
            if b:
                x=b&-b
                v=list(rem);v[i]^=x
                visit(shift(B,x.bit_length()-1),tuple(v))
    visit(C,tuple(blocks))
    hist={tuple((B&m).bit_count() for m in gm) for B in orders}
    # Apply the same certificate to the uniform bulk alone: every
    # completion contains N-1 of L, and its own shattered 4-sets
    # are anchored in the completion.
    orders.clear();visit(L,tuple(blocks))
    hist2={tuple((B&m).bit_count() for m in gm) for B in orders}
    n=len(groups);varbounds=list(bounds)
    for i,g in enumerate(groups):
        s=g[0]
        anchored=(s.bit_count()==4 and (C&((1<<s)|(1<<(511^s))))!=0)
        varbounds.append((0,int(anchored)))
        add({n+i:1,i:-1},0)
        if s.bit_count()==4:
            # If no allowed empty/full witness exists other than an
            # anchor, every completion shattering s must anchor it.
            anch=(1<<s)|(1<<(511^s))
            if any(not any((x&s)==u for x in elems(C&~anch)) for u in (0,s)):
                add({i:1,n+i:-1},0)
    for row in hist:add({i:-x for i,x in enumerate(row) if x},-1000)
    for row in hist2:
        add({i+(n if groups[i][0].bit_count()==4 else 0):-x
             for i,x in enumerate(row) if x},-999)
    # When constraints from the two sources coincide, both are retained
    # by keeping the smaller RHS (the full-container inequality).
    ar=[];ac=[];av=[];rhs=[]
    for k,(row,b) in enumerate(rows.items()):
        for i,x in row: ar.append(k);ac.append(i);av.append(x)
        rhs.append(b)
    A=coo_matrix((np.array(av,dtype=np.int64),(ar,ac)),shape=(len(rhs),2*n)).tocsr()
    c=np.zeros(2*n,dtype=np.int64)
    for i,g in enumerate(groups):
        k=g[0].bit_count()
        c[i]=mult[i]*({2:63,3:48,4:14}.get(k,0))
        c[n+i]=mult[i]*14*(k==4)
    lb=np.array([v[0] for v in varbounds],dtype=np.int64)
    ub=np.array([v[1] for v in varbounds],dtype=np.int64)
    print("forced,rank,capacity,orders,distinct full/uniform shift inequalities",
          f,r,C.bit_count(),len(orders),len(hist),len(hist2),flush=True)
    for N in (86,88,90,92,93,94,96,98):
        if N>C.bit_count():continue
        b=np.array([(-N if z==-1000 else 1-N if z==-999 else z) for z in rhs],dtype=np.int64)
        res=linprog(c,A_ub=A,b_ub=b,bounds=varbounds,method="highs")
        if not res.success:print(N,res.message);continue
        scale=1000000
        y=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
        red=c*scale-A.T@y
        exact=int(b@y+np.maximum(red,0)@lb+np.minimum(red,0)@ub)
        print(" N / certified lower bound on 14(6D9-t4)",N,
              756-84*N-((-exact)//scale),flush=True)
for f in (135,387,159):
    test(f,5)
```
