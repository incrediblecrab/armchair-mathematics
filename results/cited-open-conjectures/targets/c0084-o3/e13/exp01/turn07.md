```python
import itertools as it
import hashlib, time
from collections import Counter
import numpy as np

# Independent n=5 check. Use only subwords and single-letter deletions
# for interval membership and degrees; no support or mirror-count tables.
start=time.monotonic()
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def positive(a): return next(i for i in a if i)>0
def dot(a,b): return sum(x*y for x,y in zip(a,b))
G=sorted(act(tuple(e*i for i,e in zip(E,s)),p) for p in it.permutations(E)
         for s in it.product((-1,1),repeat=3))
gi={g:i for i,g in enumerate(G)}
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
A=[a for a in it.product((-1,0,1),repeat=3) if 0<dot(a,a)<=2 and positive(a)]
n=5
pts=[p for p in it.product(range(-2*n,2*n+1),repeat=3)
     if sum(p)%2==0 and sum(map(abs,p))<=2*n]
pi={p:i for i,p in enumerate(pts)}
def ID(p,g): return 48*pi[p]+gi[g]
def obj(x): return pts[x//48],G[x%48]
B=len(pts)*48
neg=np.array([[int(not positive(act(inv(g),a))) for a in A] for g in G],np.int16)
lens=np.abs((np.array(pts,np.int16)@np.array(A,np.int16).T)[:,None,:]-neg).sum(-1).ravel()
step=np.full((4,B),-1,np.int32)
for s,(b,f) in enumerate(S):
    fg=np.array([gi[act(f,g)] for g in G])
    for i,p in enumerate(pts):
        z=tuple(a+c for a,c in zip(b,act(f,p)))
        if z in pi: step[s,48*i:48*i+48]=48*pi[z]+fg
root=ID(O,E)
des=np.full(B,-1,np.int8)
for s in reversed(range(4)):
    image=step[s]
    des[(image>=0)&(lens[image]==lens-1)]=s
assert np.array_equal(des<0,np.arange(B)==root)

# For the chosen reduced word x=s*u, the deletion products are u
# together with s*z for every deletion product z of u, reduced or not.
down=np.full((B,int(lens.max())),-1,np.int32)
for l in range(1,1+int(lens.max())):
    for s in range(4):
        ids=np.flatnonzero((lens==l)&(des==s))
        us=step[s,ids]
        down[ids,0]=us
        down[ids,1:l]=step[s,down[us,:l-1]]
        nbr=down[ids,:l]
        assert np.all(nbr>=0) and np.all(lens[nbr]<l)
        assert np.all(np.diff(np.sort(nbr,axis=1),axis=1)>0)
upper,slot=np.nonzero(down>=0)
upper=upper.astype(np.int32); lower=down[upper,slot]; del down,slot
cov=lens[upper]==lens[lower]+1
cu,cl=upper[cov],lower[cov]
layers=[(cu[b],cl[b]) for l in range(int(lens.max()),0,-1) if (b:=lens[cu]==l).any()]
def interval(w):
    wd=[]
    while w!=root:
        s=des[w]; wd.append(s); w=step[s,w]
    live=np.zeros(B,bool); live[root]=True
    for s in reversed(wd):
        image=step[s,live]
        assert np.all(image>=0)
        live[image]=True
    return live

old={E,*[f for _,f in S[1:]]}
factors=[h for h in G if h not in old]
V=[tuple(d*(i==j) for j in range(3)) for i in range(3) for d in (-2,2)]
p0=(-7,-1,-2); g0=(1,-3,2); x0=ID(p0,g0)
ax=(1,-1,0); f=(2,1,3); M=dot(p0,ax)
oldids=[ID(tuple(t+(k-M)*a for t,a in zip(p0,ax)),act(f,g0)) for k in (-6,1)]
upx=upper[lower==x0]
summary=Counter(); outcomes=Counter(); sample={}
digest=hashlib.sha256()
for v,h in it.product(V,factors):
    w=ID(tuple(n*i for i in v),h)
    live=interval(w); active=live[upper]; lo=lower[active]
    assert np.all(live[lo])
    q=lens+np.bincount(lo,minlength=B)-lens[w]
    assert q[live].min()==0 and q[w]==0
    P=live&(q>0); Z=live&(q==0)
    D=Z&(np.bincount(lower[P[upper]],minlength=B)>0)
    U=Z&~D
    above=P.copy()
    for hi,low in layers:
        above[low[above[hi]]]=True
    covered=Z&(np.bincount(cl[P[cu]],minlength=B)>0)
    summary.update(tops=1,vertices=int(live.sum()),positive=int(P.sum()),
                   detected_zeros=int(D.sum()),undetected_zeros=int(U.sum()),
                   detected_without_positive_cover=int((D&~covered).sum()),
                   undetected_below_positivity=int((U&above).sum()),
                   obstruction_edges=int((U[cl]&D[cu]).sum()))
    assert not np.any(D&~above)
    for arr in (live,P,D,above):
        digest.update(np.packbits(arr,bitorder="little").tobytes())
    if v==(0,-2,0):
        status=("outside" if not live[x0] else "positive" if P[x0] else
                "regular above" if not above[x0] else "detected zero")
        retained=sum(bool(P[u]) for u in oldids) if Z[x0] else None
        outcomes[status,retained]+=1
        if status=="detected zero":
            det=sorted((int(lens[u]-lens[x0]),int(q[u]),obj(u)) for u in upx if P[u])
            sample.setdefault(retained,(h,int(lens[w]),int(lens[x0]),det))
print("n=5 independent direct-subword census:",dict(summary))
print("direct-subword/deletion digest:",digest.hexdigest())
print("fixed regression base under 44 changed finite parts (status, surviving old detectors):",
      sorted(outcomes.items(),key=str))
for k,v in sorted(sample.items()):
    print("first directly detected zero with",k,"old detectors; h, top/base lengths, all positive neighbors:",v)
print("seconds:",round(time.monotonic()-start,2))
```
