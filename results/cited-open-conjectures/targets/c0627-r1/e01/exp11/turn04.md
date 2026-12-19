```python
from itertools import product
from time import monotonic
import numpy as np

def matrices(q):
    return [(a,b,c,d) for a,b,c,d in product(range(1,q), repeat=4)
            if (a*d-b*c)%2 and (a+b)%q and (c+d)%q and (a,c)<(b,d)]

def ends(q):
    return [[(s+(b*s)%q, (s-1)%q+(b*s-1)%q+1) for s in range(q)]
            for b in range(2,q)]

def degrees(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit

# Just test the degrees needed for rank coverage, not every degree.
# Prefix 0->s->t; normalizing s by an odd unit does not restrict t.
q=8
start=monotonic()
profiles=set()
for a,b,c,d in matrices(q):
    h=pow(a*d-b*c,-1,q)
    E=[]
    for s in range(q):
        row=[]
        for t in range(q):
            x=h*(-d*s-b*t)%q
            y=h*(c*s+a*t)%q
            row.append((1<<(x+y)) | (1<<((x-1)%q+(y-1)%q+1)))
        E.append(row)
    for u in ends(q):
        P=[0]*q
        for row,(i,j) in zip(E,u):
            for t,z in enumerate(row):
                P[t] |= (z<<i)|(z<<j)
        profiles.add(tuple(P))
profiles=sorted(profiles)
print("q=8 distinct prefixes",len(profiles),flush=True)

# Reversal by negating and swapping rows gives all suffix profiles.
# Compute the exact number of ordered profile pairs missing each target.
ix=[[0]*31 for _ in range(q)]
keys=[]
for k,P in enumerate(profiles):
    K=[(t,d) for t,z in enumerate(P) for d in degrees(z)]
    keys.append(K)
    for t,d in K:
        ix[t][d] |= 1<<k
full=(1<<len(keys))-1
for L in (25,32,40):
    missing=0
    for K in keys:
        cover=0
        for t,d in K:
            if 0<=L-d<=30:
                cover |= ix[t][L-d]
                if cover==full: break
        missing+=(full^cover).bit_count()
    print("q=8 four arbitrary links, endpoints zero, target",L,
          "missing ordered profile pairs",missing,"of",len(keys)**2,flush=True)
print("q=8 seconds",round(monotonic()-start,2),flush=True)

# For q=16, all three-link 0->0 supports are symmetric about 93/2:
# complement the selected terms within each of the three whole atoms.
# Thus the low limb alone determines their exact intersection.
q=16
Ds=matrices(q)
ends16=np.asarray(ends(q),dtype=np.uint64)
s=np.arange(q)[None,:,None]
t=np.arange(q)[None,None,:]
OR=np.bitwise_or.reduce
AND=np.bitwise_and.reduce
lower=(1<<47)-1
start=monotonic()
done=0
for lo in range(0,len(Ds),64):
    batch=Ds[lo:lo+64]
    a,b,c,d=np.asarray(batch,dtype=np.int64).T[:,:,None,None]
    h=np.array([pow(a*d-b*c,-1,q) for a,b,c,d in batch])[:,None,None]
    x=h*(-d*s-b*t)%q
    y=h*(c*s+a*t)%q
    z=(np.uint64(1)<<(x+y).astype(np.uint64)) | (
       np.uint64(1)<<(((x-1)%q+(y-1)%q+1).astype(np.uint64)))
    for u in ends16:
        W=OR((z<<u[None,:,0,None]) | (z<<u[None,:,1,None]),axis=1)
        V=(W[:,None,:]<<ends16[None,:,:,0]) | (W[:,None,:]<<ends16[None,:,:,1])
        lower &= int(AND(OR(V,axis=2).ravel()))
    done+=len(batch)
    if monotonic()-start>115: break
common=lower
for i in degrees(lower):
    common |= 1<<(93-i)
print("q=16 middle matrices completed",done,"of",len(Ds),"normalized triples",
      done*14**2,"intersection",list(degrees(common)),flush=True)
```
