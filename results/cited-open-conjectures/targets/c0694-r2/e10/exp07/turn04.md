```python
from itertools import permutations, combinations
from collections import Counter
import hashlib
import numpy as np

def rot(w,k):
    k %= len(w)
    return w[k:]+w[:k]
def sw(w,i,j):
    v=list(w)
    v[i],v[j]=v[j],v[i]
    return tuple(v)
reps=[(1,)+p for p in permutations(range(2,8))]
rid={p:i for i,p in enumerate(reps)}
def canon(w):
    q=rot(w,w.index(8)+1)[:-1]
    h=q.index(1)
    return rid[rot(q,h)],h
t=list(combinations(range(8),2))
u=tuple(range(8))
moves={sw(u,*s) for s in t}|{sw(sw(u,*s),*v) for s in t for v in t if v!=s}
bad0=set()
for h in range(7):
    w=rot(reps[0],-h)+(8,)
    for d in moves:
        j,k=canon(tuple(w[x] for x in d))
        if k==h: bad0.add(j)
bad=np.zeros((720,720),bool)
for i,p in enumerate(reps):
    for j in bad0: bad[i,rid[tuple(p[x-1] for x in reps[j])]]=True
rng=np.random.Generator(np.random.PCG64(3607))
gs=rng.permutation(720).reshape(90,8)
while True:
    dirty=np.argwhere(np.triu(bad[gs[:,:,None],gs[:,None,:]],1))
    if not len(dirty): break
    changed=False
    for z in rng.permutation(len(dirty)):
        g,a,b=map(int,dirty[z])
        for i in (a,b):
            v=gs[g,i]
            keep=np.delete(gs[g],i)
            ok=~bad[gs[:,:,None],keep].any(axis=2)
            nbad=bad[v,gs]
            ok &= (nbad.sum(axis=1)[:,None]-nbad==0)
            ok[g]=False
            cs=np.flatnonzero(ok)
            if len(cs):
                k,j=divmod(int(rng.choice(cs)),8)
                gs[g,i],gs[k,j]=gs[k,j],v
                changed=True
                break
        if changed: break
    assert changed
assert hashlib.sha256(gs.astype("<u2").tobytes()).hexdigest()=="c7b3450347ed3c875e866181b0fd2ea3e7a80de7bea2dad88e1774ac3fd4fb2d"
group=np.empty(720,dtype=int)
group[gs.ravel()]=np.repeat(np.arange(90),8)
W=list(permutations(range(1,9)))
wid={w:i for i,w in enumerate(W)}
def col(w):
    i,h=canon(w)
    return 7*group[i]+h
C=np.array([col(w) for w in W],dtype=np.int16)
B=np.array([[C[k]]+[C[wid[sw(w,*s)]] for s in t] for k,w in enumerate(W)],dtype=np.int16)
assert np.all(np.diff(np.sort(B,axis=1),axis=1)>0)

# Fix the physical slot p to be the transported image of root color j.
# For each order w on ******** 9 ... 34, at most ONE of w and its
# 561 ordinary transposition neighbors may use p. Two neighbors have
# equal parity and identical marker order; w versus a neighbor has
# opposite parity and therefore differs by swapping the two markers too.
# All 325 outside-outside swaps, and the 52 swaps of the first/last
# star with an outside token, preserve C(w) (rotation or identity).
# Their inverse images of p must be 377 distinct root colors.
I=np.arange(630)
preserving=325+2*26
F=np.ones((630,630),bool)
F[B,C[:,None]]=False
assert np.array_equal(F,F.T)
Y={}
A={}
P={}
for i in range(1,7):
    Y[i]=np.array([C[wid[w[:i]+w[i+1:]+w[i:i+1]]] for w in W],dtype=np.int16)
    A[i]=np.ones((630,630),bool)
    A[i][B,Y[i][:,None]]=False
    P[i]=np.zeros((630,630),bool)
    P[i][Y[i],C]=True

# Take the hardest root-color/star combination by a deterministic criterion.
# One impossible root color suffices, since the base transport is bijective.
j,i=min(((j,i) for i in Y for j in range(630)),
        key=lambda z:(int(F[z[0]].sum())+int(A[z[1]][z[0]].sum()),z))
free=F[j]
allow=I[A[i][j]]
budget=int(free.sum())-preserving
print("fixed root color, moving star (one-based):",j,i+1)
print("free root colors, required intact, exclusion budget:",int(free.sum()),preserving,budget)
print("admissible target colors:",allow.tolist())
def mask(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")
M=[mask(P[i][a]&free) for a in allow]
print("individual free-color exclusions:",sorted(Counter(m.bit_count() for m in M).items()))

# For this moving star, the 26 outside tokens need distinct target colors.
# Selecting any target eliminates its entire projected mask from the
# 377 intact colors. Enumerate exactly until the first impossible size.
prev=[(-1,0)]
for k in range(1,27):
    nxt=[]
    total=0
    smallest=631
    for last,old in prev:
        for q in range(last+1,len(M)):
            U=old|M[q]
            size=U.bit_count()
            smallest=min(smallest,size)
            if size<=budget:
                total+=1
                if len(nxt)<300000:
                    nxt.append((q,U))
    print("subset size, viable subsets, minimum union among extensions:",k,total,smallest,flush=True)
    if total==0:
        print("EXCLUDED: at most",k-1,"of the required 26 outside-token swaps can be assigned.")
        break
    if len(nxt)<total:
        print("exhaustive enumeration stopped at memory bound")
        break
    prev=nxt
```
