```python
import itertools as it
import time
from collections import Counter
import numpy as np

# A tight 9-cycle with eight icosahedral terminals leaves four core
# vertices outside it. They cannot induce K4. Complete all missing labels
# legally, but forget one edge between the four extras: the two ends of
# this missing edge can be extended independently over the other two.
start = time.monotonic()
R = range(9)
def tri(a,b,c):
    return 2*max(a,b,c) <= a+b+c <= 9
rim = [[0 if i==j else (abs(i-j) if abs(i-j)%2==0 else 9-abs(i-j))//2
        for j in R] for i in R]
words = []
def gen(w):
    if len(w)==9:
        words.append(w)
        return
    for p in range(1,5):
        if all(tri(rim[len(w)][j],p,b) for j,b in enumerate(w)):
            gen(w+(p,))
gen(())
ix = {w:i for i,w in enumerate(words)}
syms = [[ix[tuple(w[(s+j*d)%9] for j in R)] for w in words]
        for s in R for d in (1,-1)]
masks = [a for a in range(128) if a.bit_count()==3]
d = np.array([[(a^b).bit_count()//2 for b in masks] for a in masks])
cols = []
def orbit(v,groups):
    if len(v)==9:
        if d[v[-1],v[0]]==3:
            cols.append(v)
        return
    for j,z in enumerate(masks):
        if v and d[v[-1],j]!=3:
            continue
        if all(not (q&~z) or (q&z)<((q&~z)&-(q&~z)) for q in groups):
            orbit(v+(j,),tuple(t for q in groups for t in (q&z,q&~z) if t))
orbit((),(127,))
h,n = len(cols),len(words)
def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def indices(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x

N = np.array([[sum(1<<j for j in range(35) if p-1<=d[a,j]<=p)
               for p in range(1,5)] for a in range(35)],dtype=np.uint64)
W = np.array(words)
dom = np.zeros((h,n),dtype=np.uint64)
for t,c in enumerate(cols):
    dom[t] = np.bitwise_and.reduce([N[a,W[:,u]-1] for u,a in enumerate(c)])
di = [[tuple(indices(int(x))) for x in row] for row in dom]

# The bit for a leaf (word w, labels q,r to the two roots) is
# 16*w + 4*(q-1) + (r-1). Precompute all leaves accepted at once by
# each concrete root coloring, without assuming independent rim laws.
both = N[:,None,:,None] & N[None,:,None,:]
cover=[]
for t in range(h):
    ok = (both[:,:,None,:,:] & dom[t,None,None,:,None,None])!=0
    packed_rows=np.packbits(ok.reshape(35,35,-1),axis=2,bitorder="little")
    cover.append([[int.from_bytes(row.tobytes(),"little") for row in block]
                  for block in packed_rows])
ok = np.zeros((n,n,4),dtype=bool)
for p in range(1,5):
    ok[:,:,p-1] = ((np.abs(W[:,None,:]-W[None,:,:])<=p) &
                    (W[:,None,:]+W[None,:,:]>=p) &
                    (W[:,None,:]+W[None,:,:]+p<=9)).all(axis=2)
left = [packed(np.broadcast_to(a[:,:,None],(n,4,4))) for a in ok]
right = [packed(np.broadcast_to(a[:,None,:],(n,4,4))) for a in ok]
triangle = [packed(np.broadcast_to(np.array([[tri(p,q,r) for r in range(1,5)]
                                             for q in range(1,5)]),(n,4,4)))
            for p in range(1,5)]
print("C9 rim laws",h,"attachment words",n,flush=True)

# Also test arbitrary trees of extras using a single fixed rim law.
tree_ok=[]
for t in range(h):
    live=[int(v) for v in dom[t]]
    while True:
        prev=live[:]
        supports=[[all(any(int(N[a,p]) & prev[j] for a in [b])
                           for j in np.flatnonzero(ok[i,:,p]))
                   for p in range(4)] for i,b in []]  # no materialized tensor
        for i in range(n):
            new=0
            for b in indices(prev[i]):
                if all(all(int(N[b,p]) & prev[j] for j in np.flatnonzero(ok[i,:,p]))
                       for p in range(4)):
                    new |= 1<<b
            live[i]=new
        if live==prev or not all(live):
            break
    if all(live):
        tree_ok.append(t)
print("fixed rim laws universally extending over any tree of extras:",tree_ok,flush=True)

states=Counter()
tests=Counter()
bad=[]
visited=set()
for i in range(n):
    for j in range(i,n):
        if (i,j) in visited:
            continue
        visited.update(tuple(sorted((s[i],s[j]))) for s in syms)
        for p0 in np.flatnonzero(ok[i,j]):
            p=int(p0)+1
            want=left[i]&right[j]&triangle[p0]
            tests["root profiles"]+=1
            tests["individual leaf types"]+=want.bit_count()
            tests["unordered leaf pairs with repetition"]+=want.bit_count()*(want.bit_count()+1)//2
            got=set()
            universal=False
            best=0
            for t in range(h):
                for a in di[t][i]:
                    bs=int(N[a,p0])&int(dom[t,j])
                    for b in indices(bs):
                        v=cover[t][a][b]&want
                        if v==want:
                            universal=True
                            break
                        got.add(v)
                        if v.bit_count()>best.bit_count():
                            best=v
                    if universal:
                        break
                if universal:
                    break
            if universal:
                states["one root law covers arbitrarily many leaves"]+=1
                continue
            # Pairs wholly inside 'best' are already certified; for each
            # remaining leaf, union exactly the laws supporting that leaf.
            unresolved=None
            for z in indices(want&~best):
                bit=1<<z
                u=0
                for a in got:
                    if a&bit:
                        u |= a
                        if u==want:
                            break
                if u!=want:
                    unresolved=(z,next(indices(want&~u)))
                    break
            if unresolved is None:
                states["all pairs covered, no common universal law"]+=1
            else:
                states["incompatible leaf pair"]+=1
                if len(bad)<5:
                    decode=lambda z:(words[z//16],1+(z//4)%4,1+z%4)
                    bad.append((words[i],words[j],p,*map(decode,unresolved)))
print("C9 + K4-minus-an-edge:",dict(tests),dict(states),"first failures",bad,
      "seconds",round(time.monotonic()-start,2),flush=True)
```
