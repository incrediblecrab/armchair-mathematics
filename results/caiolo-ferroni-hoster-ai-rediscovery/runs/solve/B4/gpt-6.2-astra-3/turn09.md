```python
from itertools import combinations
from functools import cache
from math import comb
import time
import numpy as np
start=time.monotonic()

# The two halves are the nonzero points of F_2^4 and the affine coset of size 16.
# AGL(4,2) acts on the latter by restrictions of GL(5,2) preserving the former.
def subsets_table(images):
    a=np.zeros(1<<len(images),dtype=np.int32)
    for i,b in enumerate(images):
        a[1<<i:2<<i]=a[:1<<i]|b
    return a
perms=[]
for j in range(3):
    perms.append(tuple(x^(((x>>j ^ x>>(j+1))&1)*(3<<j)) for x in range(16)))
perms.extend((tuple(x ^ ((x&1)<<1) for x in range(16)), tuple(x^1 for x in range(16))))
perms=[subsets_table([1<<j for j in g]) for g in perms]
seen=bytearray(65536); reps=[]
for i in range(65536):
    if seen[i]:continue
    seen[i]=1; todo=[i];size=0
    while todo:
        b=todo.pop();size+=1
        for g in perms:
            t=g[b]
            if not seen[t]:seen[t]=1;todo.append(t)
    reps.append((i,size))
print("affine subset orbits",len(reps),flush=True)

# Give each ambient subspace coordinates in which its points are 1,...,2^j-1.
@cache
def spaces(n,j):
    ans={}
    for bs in combinations(range(1,1<<n),j):
        pts=[0]
        for b in bs:
            if b in pts:break
            pts.extend([p^b for p in pts])
        else:ans.setdefault(tuple(sorted(pts)),tuple(pts[1:]))
    return tuple(ans.values())
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
# Each table is zero on non-spanning subsets, otherwise the augmented gamma.
L=[np.array([[1]],dtype=np.int32)]
def add(acc,look,d):
    for i,u in enumerate(path(d)):
        for j in range(look.shape[1]):
            acc[:,i+j]+=u*look[:,j]
for n in range(1,5):
    m=(1<<n)-1;N=1<<m
    acc=np.zeros((N,1+n//2),dtype=np.int32)
    spans=np.ones(N,dtype=bool)
    masks=np.arange(N,dtype=np.int32)
    for j in range(n):
        for pts in spaces(n,j):
            idx={p:i for i,p in enumerate(pts)}
            proj=subsets_table([1<<idx[p] if p in idx else 0 for p in range(1,m+1)])
            if j==n-1:
                spans&=(masks & ((N-1)^sum(1<<(p-1) for p in pts)))!=0
            add(acc,L[j][proj]*((-1)**(n-j-1)),n-j)
    acc[~spans]=0;L.append(acc)
print("lookup sizes",[len(z) for z in L],flush=True)

# Rank five: compute three gamma coefficients for each spanning subset.
shape=[]
for j in range(5):
    for pts in spaces(5,j):
        idx={p:i for i,p in enumerate(pts)}
        inside=subsets_table([1<<idx[p] if p in idx else 0 for p in range(1,16)]).astype(np.int16)
        outside=[sum(1<<idx[p] for p in pts if p>=16 and (b>>(p-16))&1) for b,_ in reps]
        maskin=sum(1<<(p-1) for p in pts if p<16)
        maskout=sum(1<<(p-16) for p in pts if p>=16)
        shape.append((j,inside,outside,maskin,maskout))
masks=np.arange(32768,dtype=np.int32)
nspan=0;least=None;closest=None
for h,(b,mult) in enumerate(reps):
    a=np.zeros((len(masks),3),dtype=np.int32); spans=np.ones(len(masks),dtype=bool)
    for j,inside,outside,mi,mo in shape:
        add(a,L[j][inside|outside[h]]*((-1)**(4-j)),4-j)
        if j==4 and not b&~mo:spans&=(masks&(32767^mi))!=0
    nspan+=int(spans.sum())*mult
    ii=np.nonzero(spans)[0]
    if not len(ii):continue
    p,q,t=a[ii].astype(np.int64).T
    disc=q*q-4*p*t
    if np.any((p<=0)|(q<0)|(t<0)|(disc<0)):
        i=np.nonzero((p<=0)|(q<0)|(t<0)|(disc<0))[0][0]
        print("INSPECT",b,ii[i],a[ii[i]],disc[i],flush=True);break
    i=np.argmin(disc)
    if least is None or disc[i]<least[0]:least=(int(disc[i]),int(ii[i]),b,a[ii[i]].tolist())
    # Nearest approach to negative discriminant measured relative to q^2.
    for i0 in [np.argmin(disc/(q*q))]:
        frac=(int(disc[i0]),int(q[i0])**2)
        if closest is None or frac[0]*closest[0][1]<frac[1]*closest[0][0]:
            closest=(frac,int(ii[i0]),b,a[ii[i0]].tolist())
else:
    print("spanning labeled subsets",nspan,"least discriminant",least,"closest relative",closest)
    # Independent count by the subspace-lattice Mobius function.
    print("expected",sum(len(spaces(5,j))*(-1)**(5-j)*2**comb(5-j,2)*2**((1<<j)-1) for j in range(6)))
print("seconds",round(time.monotonic()-start,1))
```
