```python
from itertools import product, combinations
from functools import reduce
from operator import and_, or_
import numpy as np

def matrices(q):
    return [(a,b,c,d) for a,b,c,d in product(range(1,q),repeat=4)
            if (a*d-b*c)&1 and (a+b)%q and (c+d)%q and (a,c)<(b,d)]

def boundary(q,b):
    return [((s%q)+(b*s%q), (s-1)%q+(b*s-1)%q+1) for s in range(q)]

def pack(x):
    return [i for i in range(x.bit_length()) if x>>i&1]

def addsets(a,b):
    return reduce(or_,(a<<j for j in pack(b)),0)

def forced_ranks(q,blocks):
    H=2*q-1
    F=[1]
    for r in range(1,2*H+10):
        F.append(reduce(or_,(addsets(F[r-b],M) for b,M in blocks if b<=r),0))
    misses=[r for r in range(5,len(F)) if r%H and not(F[r]>>(q*r)&1)]
    print("q",q,"concatenation misses through",len(F)-1,misses,
          "; add",H,"arbitrary links using",q,"whole atoms to extend any certificate")
    return misses

# Save every exact 0->t support of a two-link prefix for q=8.
# A suffix t->0 is the reverse of such a prefix: reverse link order
# and replace every D by minus its row swap. A boundary unit scaling
# only rescales the adjacent row of the next matrix.
def prefixes(q):
    out=set()
    for a,b,c,d in matrices(q):
        h=pow(a*d-b*c,-1,q)
        edge=[]
        for s in range(q):
            row=[]
            for t in range(q):
                x=h*(-d*s-b*t)%q
                y=h*(c*s+a*t)%q
                row.append((1<<(x+y))|(1<<((x-1)%q+(y-1)%q+1)))
            edge.append(row)
        for B in range(2,q):
            w=[0]*q
            for row,(i,j) in zip(edge,boundary(q,B)):
                for t,z in enumerate(row):
                    w[t] |= (z<<i)|(z<<j)
            out.add(tuple(w))
    return sorted(out)

q=8
H=2*q-1
pref=prefixes(q)
keys=[[(t,d) for t,z in enumerate(P) for d in pack(z)] for P in pref]
# Inverted index: bit i says that suffix i from t has degree d.
ix=[[0]*(2*H+1) for _ in range(q)]
for i,ks in enumerate(keys):
    for t,d in ks: ix[t][d] |= 1<<i
full=(1<<len(pref))-1
C4=0
for L in range(4*H+1):
    for ks in keys:
        cover=0
        for t,d in ks:
            if 0<=L-d<=2*H:
                cover |= ix[t][L-d]
                if cover==full: break
        if cover!=full: break
    else:
        C4 |= 1<<L
print("q=8 distinct two-link profiles",len(pref),"common four-link degrees",pack(C4))
C3=sum(1<<d for d in [0,15,16,21,22,23,24,29,30,45])
forced_ranks(8,[(1,1|(1<<15)),(2,1|(1<<15)|(1<<30)),(3,C3),(4,C4)])

# For q=16 compute the intersection of exact three-link supports for
# ALL normalized ends and admissible middle matrices. A two-link
# support fits in 63 bits; use two uint64 limbs for the third link.
q=16
H=2*q-1
Ds=matrices(q)
ends=np.array([boundary(q,b) for b in range(2,q)],dtype=np.uint64)
s=np.arange(q)[None,:,None]
t=np.arange(q)[None,None,:]
common=(1<<(3*H+1))-1
OR=np.bitwise_or.reduce
AND=np.bitwise_and.reduce
for lo in range(0,len(Ds),192):
    D=Ds[lo:lo+192]
    a,b,c,d=np.array(D,dtype=np.int64).T[:,:,None,None]
    h=np.array([pow(A*D0-B*C,-1,q) for A,B,C,D0 in D])[:,None,None]
    x=h*(-d*s-b*t)%q
    y=h*(c*s+a*t)%q
    z=(np.uint64(1)<<(x+y).astype(np.uint64)) | (
       np.uint64(1)<<(((x-1)%q+(y-1)%q+1).astype(np.uint64)))
    for u in ends:
        W=OR((z<<u[None,:,0,None]) | (z<<u[None,:,1,None]),axis=1)
        for v in ends:
            i,j=v[:,0],v[:,1]
            lower=int(AND(OR((W<<i)|(W<<j),axis=1)))
            upper=int(AND(OR((W>>(np.uint64(64)-i))|(W>>(np.uint64(64)-j)),axis=1)))
            common &= lower|(upper<<64)
print("q=16 middle matrices",len(Ds),"normalized triples",len(Ds)*len(ends)**2,
      "common three-link degrees",pack(common))
forced_ranks(16,[(1,1|(1<<31)),(2,1|(1<<31)|(1<<62)),(3,common)])
```
