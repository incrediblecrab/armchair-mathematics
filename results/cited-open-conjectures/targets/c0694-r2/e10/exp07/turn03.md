```python
from itertools import permutations, combinations
from collections import Counter
import hashlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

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
# For an ordinary parent with order w on the eight stars, these 29
# distinct source colors supply the closed small-transposition ball.
B=np.array([[C[k]]+[C[wid[sw(w,*s)]] for s in t] for k,w in enumerate(W)],dtype=np.int16)
assert np.all(np.diff(np.sort(B,axis=1),axis=1)>0)

# Keep the star skeleton ******** 9 ... 34. Exchange its i-th star with
# ANY of the 26 outside tokens: the star at index i moves to the end of
# the extracted small order. Transports per resulting skeleton may be
# arbitrary bijections on all 630 colors, not necessarily induced.
def move(w,i):
    return w[:i]+w[i+1:]+w[i:i+1]
def flow26(ok):
    a,b=np.where(ok)
    r=np.r_[np.full(630,1260),a,np.arange(630)+630]
    c=np.r_[np.arange(630),630+b,np.full(630,1261)]
    v=np.r_[np.full(630,26),np.ones(len(a),dtype=int),np.full(630,26)]
    G=coo_matrix((v,(r,c)),shape=(1262,1262)).tocsr()
    return int(maximum_flow(G,1260,1261).flow_value)
for i in range(8):
    Y=np.array([C[wid[move(w,i)]] for w in W],dtype=np.int16)
    forbidden=np.zeros((630,630),bool)
    forbidden[B,Y[:,None]]=True
    ok=~forbidden
    dr=ok.sum(axis=1)
    dc=ok.sum(axis=0)
    # Across the 26 distinct outside tokens, the same source slot needs
    # 26 DISTINCT target colors: if repeated, invert move on any order
    # of that color. The two exchanged words are at distance at most 2,
    # use the same physical marker slot and necessarily collide.
    f=flow26(ok)
    j=int(np.argmin(dr))
    print("star (1-based), allowed edges, row range, column range, "
          "rows/cols below 26, maxflow vs required 16380:",
          i+1,int(ok.sum()),(int(dr.min()),int(dr.max())),
          (int(dc.min()),int(dc.max())),int(sum(dr<26)),int(sum(dc<26)),f,flush=True)
    if dr[j]<26:
        print("  deficient source (group*7+phase), exhaustive admissible colors:",
              j,np.flatnonzero(ok[j]).tolist(),flush=True)
    if dc.min()<26:
        k=int(np.argmin(dc))
        print("  deficient target, exhaustive admissible source colors:",
              k,np.flatnonzero(ok[:,k]).tolist(),flush=True)
```
