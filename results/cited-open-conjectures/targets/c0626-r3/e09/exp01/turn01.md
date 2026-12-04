```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

pts = range(8)
agl = [(lambda a,b,c,t: tuple(t ^ (a if i&1 else 0) ^ (b if i&2 else 0) ^ (c if i&4 else 0) for i in pts))(a,b,c,t)
       for a,b,c in permutations(range(1,8),3) if a^b != c for t in pts]
assert len(set(agl)) == 1344
profiles = {p for p in product((1,3), (1,3), (1,3), (1,3), (0,2,4), (0,2,4), (0,2,4), (0,2,4)) if sum(p)==24}
profiles.update(p for p in product((1,3,5), repeat=8) if sum(p)==24)
reps = []
while profiles:
    p = min(profiles)
    orbit = {tuple(p[i] for i in f) for f in agl}
    reps.append((min(orbit),len(orbit)))
    profiles -= orbit
reps.sort()
print("affine orbits",len(reps),"labelled profiles",sum(s for _,s in reps),flush=True)

pairs = list(combinations(range(19),2))
pairm = np.array([(1<<i)|(1<<j) for i,j in pairs],dtype=np.int32)
size = 1<<19
wt8 = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pop(a):
    return wt8[a&255]+wt8[(a>>8)&255]+wt8[(a>>16)&255]
degree = pop(np.arange(size,dtype=np.uint32))
rows14 = np.flatnonzero(degree==14).astype(np.int32)
def section(p):
    labels = [i for i,n in enumerate(p) for _ in range(n)]
    piv,free = {},[]
    for i,c in enumerate(labels):
        a,b = 8|c,1<<i
        while a:
            j = a.bit_length()-1
            if j not in piv:
                piv[j] = a,b
                break
            u,v = piv[j]
            a,b = a^u,b^v
        if not a:
            free.append(b)
    assert len(free)==20 and free[-1]>>23==1
    # The first 19 free vectors span V intersect {x_23=0}.
    masks = np.empty(size,dtype=np.uint32)
    masks[0]=0
    for j,b in enumerate(free[:-1]):
        k=1<<j
        masks[k:2*k] = masks[:k]^b
    return labels,masks

def kernel(anf):
    # Row M, column ij: [ij subset M] omega[M minus ij].
    mat = np.empty((len(rows14),len(pairs)),dtype=np.uint8)
    for k,b in enumerate(pairm):
        mat[:,k] = ((rows14&b)==b) & anf[rows14^b]
    packed = np.packbits(mat,axis=1,bitorder="little")
    piv={}
    for raw in packed:
        r=int.from_bytes(raw.tobytes(),"little")
        while r:
            j=r.bit_length()-1
            if j not in piv:
                piv[j]=r
                break
            r ^= piv[j]
    K=[]
    for f in range(len(pairs)):
        if f in piv: continue
        v=1<<f
        for j,r in sorted(piv.items()):
            if (r&v).bit_count()&1: v |= 1<<j
        K.append(v)
    return K

def rank_two(v):
    r=[0]*19
    z=v
    while z:
        b=z&-z
        i,j=pairs[b.bit_length()-1]
        r[i]|=1<<j
        r[j]|=1<<i
        z^=b
    i,j=pairs[(v&-v).bit_length()-1]
    return set(r) <= {0,r[i],r[j],r[i]^r[j]}

totals=Counter()
for p,orbit_size in reps:
    labels,x=section(p)
    # Choose h_j zero on the section and h_j(1)=q_j(1).
    # P is invariant under complementation on V for this lift.
    anf=((pop(x)&7)==4).astype(np.uint8)
    for j in range(3):
        m=sum(1<<i for i,c in enumerate(labels) if c&(1<<j))
        anf &= (pop(x&m)&2)==0
    for j in range(19):
        v=anf.reshape(-1,2,1<<j)
        v[:,1,:]^=v[:,0,:]
    assert not np.any(anf[degree>12])
    K=kernel(anf)
    d=len(K)
    count=None
    example=None
    if d<=17:
        t=count=0
        for g in range(1,1<<d):
            t ^= K[(g&-g).bit_length()-1]
            if rank_two(t):
                count+=1
                if example is None: example=hex(t)
    totals[(d,count)]+=1
    print(''.join(map(str,p)), "orbit",orbit_size,"omega_support",int(anf[degree==12].sum()),
          "nullity",d,"tag_planes",count,"first",example,flush=True)
print("histogram (nullity,planes):orbits",dict(totals))
```
