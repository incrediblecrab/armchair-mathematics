```python
import itertools, ctypes.util, shutil
from collections import Counter
import numpy as np

def hive(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [p for p in V if min(p)>0 and sum(p)<n]
    ix = {p:k for k,p in enumerate(V)}
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    E, B, H = {}, [], []
    for p in V:
        for t,(a,b) in enumerate(D[:3]):
            q = p[0]+a,p[1]+b
            x,y = [(p[0]+D[j%6][0],p[1]+D[j%6][1]) for j in (t-1,t+1)]
            if not all(z in ix for z in (q,x,y)): continue
            E[frozenset((p,q))] = len(B)
            row = [0]*len(V)
            for z,c in [(p,1),(q,1),(x,-1),(y,-1)]: row[ix[z]]=c
            B.append(row)
    B = np.array(B,dtype=np.int64)
    A = B[:,[ix[p] for p in I]]
    for p in I:
        e = [E[frozenset((p,(p[0]+a,p[1]+b)))] for a,b in D]
        h = [(e[0],e[3]),(e[2],e[5]),(e[4],e[1])]
        assert all(np.array_equal(B[a]-B[b],B[h[0][0]]-B[h[0][1]]) for a,b in h)
        H.append(h)
    return A,H

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def splits(l,h,cap):
    dif = [l[a]-l[b] for a,b in h]
    if min(dif)==max(dif): return ()
    out = set()
    for delta in range(min(dif),max(dif)+1):
        m = list(l)
        for a,b in h:
            m[a]=min(cap,max(l[a],l[b]+delta))
            m[b]=min(cap,max(l[b],l[a]-delta))
        m=tuple(m)
        if m==l: return ()
        out.add(m)
    return tuple(sorted(out))

A,H=hive(6)
m,d=A.shape
U=np.array([v for v in itertools.product((0,1,-1),repeat=d) if any(v)],dtype=np.int8)
U=U[np.argsort(np.sum(abs(U),axis=1),kind="stable")]
T=-(A.astype(np.int8)@U.T)
cheap=T.max(axis=0)<=1
# Test the cheapest witnesses first, using bit intersections on blocks of 8 rows.
forbidden=[packed(row) for row in (T[:,cheap]>0)]
full=(1<<int(cheap.sum()))-1
tables=[]
for start in range(0,m,8):
    tab=[0]
    for f in forbidden[start:start+8]:
        tab += [x|f for x in tab]
    tables.append(tab)

def four(z):
    b=full
    for tab in tables:
        b &= ~tab[z&255]
        if b.bit_count()<3: return False
        z >>= 8
    return True

cap=int(T.max())
ok=[[packed(row<=v) for v in range(cap+1)] for row in T]
full2=(1<<len(U))-1
def four2(l):
    b=full2
    for j,k in enumerate(l):
        b &= ok[j][k]
        if b.bit_count()<3: return False
    return True

# The integral kernel of A_Z is saturated. If its rank is >=2, its
# mod-2 reduction contains an F2-plane; any row nonzero on that plane
# must have positive integer slack. Enumerate each F2-plane once.
pm=[packed((A@np.array([(p>>i)&1 for i in range(d)]))%2!=0) for p in range(1<<d)]
allrows=(1<<m)-1
count=Counter()
roots=set()
for a in range(1,1<<d):
    for b in range(a+1,1<<d):
        if b>=(a^b): continue
        z=allrows^(pm[a]|pm[b])
        if four(z):
            count["root four"]+=1
        else:
            count["root needs work"]+=1
            roots.add(z)
print("rank six lineality:",m,d,"ternary moves",len(U),"cheap moves",int(cheap.sum()),
      "plane counts",dict(count),"distinct residual masks",len(roots),flush=True)

seen=set()
opens=[]
stack=[tuple(1-((z>>j)&1) for j in range(m)) for z in sorted(roots)]
while stack:
    l=stack.pop()
    if l in seen: continue
    seen.add(l)
    if four2(l):
        count["propagated four"]+=1
        continue
    choices=[q for h in H if (q:=splits(l,h,cap))]
    if not choices:
        count["open"]+=1
        opens.append(l)
        continue
    count["split"]+=1
    stack.extend(min(choices,key=lambda q:(len(q),-min(sum(m) for m in q))))
print("final counts",dict(count),"first open",opens[:1],flush=True)
print("exact solver availability:",
      {k:ctypes.util.find_library(k) for k in ("z3","isl","cddgmp","gmp")},
      {k:shutil.which(k) for k in ("z3","g++","normaliz")})
```
