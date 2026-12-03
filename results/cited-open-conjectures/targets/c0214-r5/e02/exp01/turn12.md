```python
from fractions import Fraction as F
from itertools import product
from math import comb
import sympy as sp

# Look for a short local certificate of s Z Q + y Q Z = D Z.
# A state has three gaps between four partial part counts. In ZQ
# their order is (zeta gap, lower Q gap, upper Q gap); in QZ it
# is (lower Q gap, upper Q gap, zeta gap). The closed Q state has
# a unique continuation as long as the outer path stays admissible.
y,s = F(2,5),F(3,5)
def states(h):
    return [(side,-1,-1) for side in range(2)] + [
        (side,j,k) for side in range(2)
        for j in range(h+1) for k in range(h-j+1)]

def transitions(h,state,u,v):
    side,j,k = state
    if j<0:
        if h+v-u>=-1:
            yield state,1
        return
    g = h-j-k
    for bit in (0,1):
        p,q,dg = (bit,v,bit-u) if side==0 else (u,bit,v-bit)
        if g+dg<0:
            continue
        if j==k==0 and (p,q)==(1,0):
            yield (side,-1,-1),1
            continue
        w = (1 if p==1 and j==0 else y)*(1 if q==0 and k==0 else s)
        for mid in (0,1):
            jj,kk = j+mid-p,k+q-mid
            if min(jj,kk)>=0:
                yield (side,jj,kk),w

def extend(A,h,u,v):
    B = {}
    for st,a in A.items():
        for end,w in transitions(h,st,u,v):
            B[end] = B.get(end,0)+a*w
    return B

# Seek identities of reachable active weights, grouped by the
# diagonal j+k. Compute the exact ranks rather than fitting totals.
W = {(0,0,0):s,(1,0,0):y}
bases = {0:[W]}
def columns(h):
    return [st for st in states(h) if st[1]>=0]

def independent(vectors,h):
    cols = columns(h)
    if not vectors or not cols:
        return []
    M=sp.Matrix([[a.get(c,0) for c in cols] for a in vectors])
    ids=M.T.rref()[1]
    return [vectors[i] for i in ids]

acc = {0:[W]}
for length in range(1,7):
    nxt={}
    for h,ws in bases.items():
        for u,v in product((0,1),repeat=2):
            h2=h+v-u
            if not 0<=h2<=4:
                continue
            for A in ws:
                B=extend(A,h,u,v)
                assert sum(B.values())==sum(A.values())
                nxt.setdefault(h2,[]).append(B)
    bases={h:independent(ws,h) for h,ws in nxt.items()}
    for h,ws in bases.items():
        acc[h]=independent(acc.get(h,[])+ws,h)
for h,ws in sorted(acc.items()):
    cols=columns(h)
    print("height",h,"active states",len(cols),"reachable linear rank",len(ws),flush=True)
    M=sp.Matrix([[a.get(c,0) for c in cols] for a in ws])
    if h in (1,2):
        for v in M.nullspace():
            print("  invariant",[(cols[i],x) for i,x in enumerate(v) if x],flush=True)

# Compare the two projections one would get by deleting the middle
# intermediate path, for each physical gap split i+(h-i).
for h,ws in sorted(acc.items()):
    for rep in ws:
        L = [sum(a for (side,j,k),a in rep.items()
                 if side==0 and j>=0 and h-j-k==i) for i in range(h+1)]
        R = [sum(a for (side,j,k),a in rep.items()
                 if side==1 and j==i) for i in range(h+1)]
        if any(s*r!=y*l for l,r in zip(L,R)):
            break
    else:
        print("first-gap proportionality holds at height",h)
```
