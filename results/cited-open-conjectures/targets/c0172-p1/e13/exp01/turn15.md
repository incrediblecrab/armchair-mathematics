```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
import time, base64, zlib, json

tic=time.monotonic()
pc=np.array([i.bit_count() for i in range(16)],np.uint8)
def edge(a,b):return min(a,b),max(a,b)

@lru_cache(None)
def disks(k,t):
    if k==2:return ((),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d:out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)

def canon(w):
    perm=list(dict.fromkeys((*w,0,1,2,3)))
    return tuple(perm.index(c) for c in w),perm
ws=sorted({canon(w)[0] for w in product(range(4),repeat=4)})
def levels(w):
    L=[]
    for i in range(4):
        m=(1<<w[i-1])|(1<<w[(i+1)%4])
        L.append((m,)+tuple(m|1<<c for c in range(4) if m.bit_count()==1 and not m>>c&1)+(15,))
    return L

grids=[]
for w in ws:
    L=levels(w);shape=tuple(map(len,L));D=int(np.prod(shape))
    fac=[int(np.prod(shape[:i],dtype=int)) for i in range(4)]
    states=np.stack([np.array(ls)[np.arange(D)//f%len(ls)] for f,ls in zip(fac,L)],axis=1)
    look=np.stack([[ls.index(15 if (m|ls[0]).bit_count()>=3 else m|ls[0]) for m in range(16)] for ls in L])
    grids.append((L,shape,D,fac,states,look))

def close(reach,wi):
    L,shape,D,fac,_,_=grids[wi]
    grid=reach.reshape((-1,)+shape[::-1])
    for i,ls in enumerate(L):
        q=np.moveaxis(grid,4-i,-1);q[...,:-1]|=q[...,-1:]
        if len(ls)>2:q[...,0]|=np.any(q[...,1:-1],axis=-1)
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(grid.reshape(-1,D),axis=1,bitorder="little")]

def direct(t,ds):
    k=4;e=4**t
    tail=(np.arange(e,dtype=np.int32)[None,:]>>(2*np.arange(t)[:,None]))&3
    inner=np.zeros((1<<t,e),np.uint8)
    for m in range(1,1<<t):
        b=m&-m;inner[m]=inner[m^b]|(1<<tail[b.bit_length()-1])
    a=np.zeros((len(ds),k+t),np.int32)
    ch=[];hits=[]
    for ix,d in enumerate(ds):
        c=h=0
        for i,j in d:
            if j<4:
                assert j==i+2
                c|=1<<i
            if i<4:h|=1<<i
            if j<4:h|=1<<j
        ch.append(c);hits.append(h)
        for i,j in d+((0,1),(1,2),(2,3),(0,3)):
            a[ix,i]|=1<<j;a[ix,j]|=1<<i
    A=a&15;B=a>>4;parts=[[] for d in ds]
    for wi,w in enumerate(ws):
        L,shape,D,fac,_,look=grids[wi]
        bw=np.array([sum(1<<c for c in {w[i] for i in range(4) if m>>i&1}) for m in range(16)],np.uint8)
        block=max(1,min(128,100000//e))
        for st in range(0,len(ds),block):
            sl=slice(st,min(st+block,len(ds)));bc=bw[A[sl]];m=len(bc)
            ok=np.ones((m,e),bool)
            for i in range(4,4+t):ok&=pc[bc[:,i,None]|inner[B[sl,i]]]>=3
            code=np.zeros((m,e),np.int32)
            for i in range(4):code+=fac[i]*look[i,bc[:,i,None]|inner[B[sl,i]]]
            code[~ok]=D
            reach=np.zeros((m,D+1),bool);reach[np.arange(m)[:,None],code]=True
            for j,val in enumerate(close(reach[:,:D],wi)):parts[st+j].append(val)
    return [(c,h,tuple(p)) for c,h,p in zip(ch,hits,parts)]

def dominates(r,s):
    return r[0]&s[0]==r[0] and r[1]&s[1]==s[1] and all(x&y==x for x,y in zip(r[2],s[2]))

front={};baseproof={}
def insert(F,r,proof):
    if any(dominates(s,r) for s in F):return False
    for s in [s for s in F if dominates(r,s)]:del F[s]
    F[r]=proof
    return True

for t in range(6):
    ds=disks(4,t)
    for j,r in enumerate(direct(t,ds)):insert(front,r,("seed",t,j))
baseproof=dict(front)
assert len(front)==42

# One layer replaces outer corner b by a new internal x in the child rim:
# add triangles a,b,x and b,c,x, where a,b,c are consecutive outer corners.
# Each triangle independently has no guard or one guard. In the latter
# case a rainbow triangle with a missing-color guard saturates all corners.
@lru_cache(None)
def trans(wi,b,guard):
    w=ws[wi];a=(b-1)%4;c=(b+1)%4;opp=(b+2)%4
    L,shape,D,fac,_,look=grids[wi];out=[]
    for x in range(4):
        if guard&1 and len({w[a],w[b],x})!=3:continue
        if guard&2 and len({w[b],w[c],x})!=3:continue
        child=list(w);child[b]=x
        cw,perm=canon(child);ci=ws.index(cw)
        cv=np.array([sum(1<<perm[j] for j in range(4) if m>>j&1) for m in range(16)],np.uint8)
        vals=cv[grids[ci][4]]
        ok=np.ones(len(vals),bool) if guard else pc[vals[:,b]|1<<w[b]]>=3
        v=vals.copy()
        v[:,a]=15 if guard&1 else vals[:,a]|1<<w[b]
        v[:,c]=15 if guard&2 else vals[:,c]|1<<w[b]
        v[:,b]=15 if guard else (1<<w[a])|(1<<w[c])|(1<<x)
        code=sum(fac[i]*look[i,v[:,i]] for i in range(4))
        code[~ok]=D
        out.append((ci,code))
    return out

@lru_cache(None)
def indices(wi,bits):
    D=grids[wi][2]
    return np.flatnonzero(np.unpackbits(np.frombuffer(bits.to_bytes((D+7)//8,"little"),np.uint8),
                                       bitorder="little")[:D])

@lru_cache(None)
def image_word(wi,b,g,childbits):
    D=grids[wi][2];reach=np.zeros(D+1,bool)
    for (ci,mapto),z in zip(trans(wi,b,g),childbits):
        reach[mapto[indices(ci,z)]]=True
    return close(reach[:D],wi)[0]

def layer(r,b,g):
    s=r[2]
    out=tuple(image_word(i,b,g,tuple(s[ci] for ci,mp in trans(i,b,g))) for i in range(len(ws)))
    ch=r[0]&(1<<((b+1)%2))
    hit=r[1]|(15^(1<<((b+2)%4)))
    return ch,hit,out

def expand(t,d,b,g):
    # Independent labeled graph construction for checking the transfer.
    a=(b-1)%4;c=(b+1)%4;x=4+t
    rename=lambda v:x if v==b else v
    E={edge(rename(i),rename(j)) for i,j in d}
    E.update((edge(a,x),edge(c,x),edge(b,x)))
    cur=x+1
    for bit,u in ((1,a),(2,c)):
        if bit&g:
            E.update(edge(cur,j) for j in (u,b,x));cur+=1
    return cur-4,tuple(sorted(E))

for t in range(3):
    for j,d in enumerate(disks(4,t)[:4]):
        r=direct(t,[d])[0]
        for b in range(4):
            for g in range(4):
                tt,dd=expand(t,d,b,g)
                assert direct(tt,[dd])[0]==layer(r,b,g),(t,j,b,g)
print("seed frontier",len(front),"direct-versus-composed checks passed",flush=True)

# The preorder is monotone under a layer: the internalized vertex has a
# three-color demand regardless of its previous activity; the other three
# activation flags and every surviving chord are mapped monotonically.
done=set();depth=0
while True:
    frontier=list(front.items())
    todo=[(r,p) for r,p in frontier if r not in done]
    if not todo:break
    depth+=1;added=0
    for r,p in todo:
        done.add(r)
        for b in range(4):
            for g in range(4):
                s=layer(r,b,g)
                if insert(front,s,(b,g,p)):added+=1
        if time.monotonic()-tic>247:break
    print("round",depth,"expanded cumulatively",len(done),"insertions",added,"frontier",len(front),
          "still seeds",sum(r in baseproof for r in front),"elapsed",round(time.monotonic()-tic,2),flush=True)
    if time.monotonic()-tic>247:break
fixed=all(r in done for r in front)
print("fixed point?",fixed,"final by chord and activation",
      sorted(Counter((r[0],r[1]) for r in front).items()),
      "frontier constructions (seed-index in root-triangle recursion, else [corner,mask,child]):",
      base64.b85encode(zlib.compress(json.dumps(list(front.values()),separators=(',',':')).encode(),9)).decode(),
      flush=True)
if fixed:
    print("among final representatives not dominated by a tested <=5-interior seed",
          sum(not any(dominates(s,r) for s in baseproof) for r in front),flush=True)
```
