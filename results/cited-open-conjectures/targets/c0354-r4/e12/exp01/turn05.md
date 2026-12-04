```python
from math import comb, gcd
from functools import cache
from hashlib import sha256
from time import monotonic
from collections import Counter
import bisect, zlib, base64
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

start = monotonic()
@cache
def ball(p,h):
    return sum(comb(p+2*h,j) for j in range(h+1))
def M(p,q,s=9):
    return (1<<(s%2))*max(ball(p,h)*ball(q,s//2-h) for h in range(s//2+1))

ij=[(h-j,j) for h in range(4) for j in range(h+1)]
C=[tuple(comb(v,i) for i in range(4)) for v in range(767)]
@cache
def budget(x,y):
    return tuple(M(x+2*i,y+2*j,9-2*(i+j)) for i,j in ij)
def bound(x,y,p,q):
    cx,cy=C[p-x],C[q-y]
    return sum(b*cx[i]*cy[j] for b,(i,j) in zip(budget(x,y),ij))
pairs=[]
for p in range(1,767):
    for q in range(1,p+1):
        m=M(p,q)
        if bound(1,1,p,q)>m and all(bound(x,y,p,q)>m for x in range(1,p+1)
             for y in range(1,q+1) if (x,y)!=(p,q)):
            pairs.append((p,q))
assert len(pairs)==139
assert sha256("".join(f"{p},{q}\n" for p,q in pairs).encode()).hexdigest()=="2319f1094d50846e6c9e60b913caffd2d73b76e66b9cf66980beab8ece0c41f8"

P=np.array([[(v>>(9-t)).bit_count() for t in range(10)] for v in range(512)],dtype=np.int16)
H=np.maximum.reduce([P[:,t,None]+P[None,:,t]-t for t in range(10)])
Z=9-P[:,9,None]-P[None,:,9]+H
basis=[(a,b) for a in range(4) for b in range(4-a)]
layers=[(v,i,j) for v in range(512) for i,j in basis if 2*i<=H[v,v] and 2*j<=Z[v,v]]
v,i,j=np.array(layers).T
G=((i[:,None]+i>H[v[:,None],v]) | (j[:,None]+j>Z[v[:,None],v]) |
   ((v[:,None]==v)&(np.maximum(i[:,None],i)+np.maximum(j[:,None],j)>3)))
classes={}
for r,row in enumerate(np.packbits(G,axis=1)): classes.setdefault(row.tobytes(),[]).append(r)
cl=list(classes.values()); reps=[c[0] for c in cl]
G=G[np.ix_(reps,reps)]
D=np.array([[sum(layers[h][1:]==ab for h in c) for ab in basis] for c in cl],dtype=np.int64)
N=len(G); degree=G.sum(axis=1)
assert N==1057 and int(G.sum())==217602
def weights(p,q):
    return D@np.array([comb(p,i)*comb(q,j) for i,j in basis],dtype=np.int64)
def masks_for(order):
    packed=np.packbits(G[np.ix_(order,order)],axis=1,bitorder="little")
    return [int.from_bytes(row.tobytes(),"little") for row in packed]
def verify(w,scale,cert):
    cover=[0]*N; total=0
    for vs,z in cert:
        assert z>0 and len(vs)>0 and all(G[a,b] for h,a in enumerate(vs) for b in vs[h+1:])
        for a in vs: cover[a]+=z
        total+=z
    assert all(cover[a]>=scale*int(w[a]) for a in range(N))
    return total,cover

def mix(x):
    x&=0xffffffff
    x=((x^(x>>16))*0x7feb352d)&0xffffffff
    x=((x^(x>>15))*0x846ca68b)&0xffffffff
    return x^(x>>16)
def greedy(w,r):
    w=list(map(int,w)); deg=list(map(int,degree))
    h=[mix(a+12345*(r+1)) for a in range(N)]
    sk=[(deg[a],h[a]) if r%3==0 else (-w[a],deg[a],h[a]) if r%3==1
        else (deg[a]*100//(1+w[a]),h[a]) for a in range(N)]
    ok=[(-w[a],deg[a],h[a]) if r%4==0 else (-w[a],-deg[a],h[a]) if r%4==1
        else (deg[a],-w[a],h[a]) if r%4==2 else (-w[a],h[a]) for a in range(N)]
    order=sorted(range(N),key=ok.__getitem__)
    inv=[0]*N
    for a,b in enumerate(order): inv[b]=a
    adj=masks_for(order); rem=[w[a] for a in order]
    active=sum(1<<a for a,z in enumerate(rem) if z); cert=[]
    for seed in sorted(range(N),key=sk.__getitem__):
        s=inv[seed]
        while rem[s]:
            vs=[s]; cand=adj[s]&active
            while cand:
                v=(cand&-cand).bit_length()-1
                vs.append(v); cand&=adj[v]
            z=min(rem[v] for v in vs)
            for v in vs:
                rem[v]-=z
                if rem[v]==0: active^=1<<v
            cert.append((tuple(order[v] for v in vs),z))
    assert not active
    return cert

done={}; pending=[]
for p,q in pairs:
    w=weights(p,q); m=M(p,q)
    for r in range(8):
        cert=greedy(w,r); total=sum(z for _,z in cert)
        if total<=m:
            assert verify(w,1,cert)[0]==total
            done[p,q]=("G",r,total)
            break
    else: pending.append((p,q))
print("greedy certificates",len(done),"pending",len(pending),"elapsed",round(monotonic()-start,1),flush=True)

rng=np.random.default_rng(970031); deg=degree/degree.max()
def sweep(x,mode):
    if mode==0: z=x+rng.random(N)*1e-8
    elif mode==1: z=x*(.6+.4*deg)+rng.random(N)*1e-8
    else: z=x*(.35+rng.random(N))+rng.random(N)*1e-8
    order=np.argsort(-z); masks=masks_for(order)
    xo=x[order].tolist(); order=order.tolist(); new={}
    for s in range(N):
        cand=masks[s]; vs=[order[s]]; val=xo[s]
        while cand:
            v=(cand&-cand).bit_length()-1
            if xo[v]<1e-10: break
            vs.append(order[v]); val+=xo[v]; cand&=masks[v]
        if val>1+1e-8 and len(vs)>1: new[tuple(sorted(vs))]=val
    return new
def matrix(cuts):
    lens=np.fromiter(map(len,cuts),dtype=np.int32,count=len(cuts))
    off=np.empty(len(cuts)+1,dtype=np.int32); off[0]=0
    np.cumsum(lens,out=off[1:])
    idx=np.fromiter((i for c in cuts for i in c),dtype=np.int32,count=int(off[-1]))
    return csr_matrix((np.ones(len(idx),dtype=np.int64),idx,off),shape=(len(cuts),N))

pool={}
for r in range(5): pool.update(dict.fromkeys(sweep(np.ones(N),r%3)))
def root(p,q):
    w=weights(p,q); m=M(p,q); local=list(pool); known=set(local)
    for it in range(90):
        if monotonic()-start>275: return
        A=matrix(local)
        res=linprog(-w,A_ub=A,b_ub=np.ones(len(local)),bounds=(0,1),method="highs-ds",
                    options={"time_limit":20.})
        if not res.success: return
        dual=np.maximum(0,-res.ineqlin.marginals)
        for h in np.flatnonzero(dual>1e-7): pool[local[h]]=None
        if -res.fun < m+1:
            for scale in (1,2,3,4,6,12,60,360,10**6):
                price=np.rint(dual*scale).astype(np.int64)
                residual=np.maximum(0,scale*w-A.T@price)
                total=int(price.sum()+residual.sum())
                if total//scale<=m:
                    cert=[(local[h],int(price[h])) for h in np.flatnonzero(price)]
                    cert.extend(((int(h),),int(residual[h])) for h in np.flatnonzero(residual))
                    t,c=verify(w,scale,cert)
                    assert t==total
                    return scale,t,c,cert
        new={}
        for r in range(6): new.update(sweep(np.maximum(0,res.x),r%3))
        add=sorted((c for c in new if c not in known),key=lambda c:-new[c])[:900]
        if not add: return
        if len(local)>4000:
            local=[c for h,c in enumerate(local) if dual[h]>1e-7 or res.ineqlin.residual[h]<1e-7][:3000]
        local.extend(add); known=set(local)

# A previously verified cover can be multiplied by n/d and repaired by
# singletons. The objective is piecewise linear; try a minimizing breakpoint.
def reuse(w,total,c):
    ids=sorted((a for a in range(N) if c[a]),key=lambda a:int(w[a])/c[a])
    slope=total-sum(c)
    n,d=0,1
    for a in ids:
        if slope>=0: break
        n,d=int(w[a]),c[a]; slope+=c[a]
    g=gcd(n,d); n//=g; d//=g
    cost=n*total+sum(max(0,d*int(b)-n*z) for b,z in zip(w,c))
    return n,d,cost//d

def varint(x):
    out=bytearray()
    while x>=128:
        out.append((x&127)|128); x>>=7
    out.append(x); return out
def encode(cert,scale):
    buf=varint(scale)+varint(len(cert))
    for vs,z in sorted((tuple(sorted(vs)),z) for vs,z in cert):
        buf+=varint(z)+varint(len(vs)); prev=-1
        for v in vs:
            buf+=varint(v-prev); prev=v
    return bytes(buf)

bases=[]; payload=bytearray(); unresolved=[]
pending.sort(key=lambda t:(0 if t==(3,2) else 1 if t==(2,2) else 2,t))
for p,q in pending:
    w=weights(p,q); m=M(p,q)
    for h,(_,_,total,c) in enumerate(bases):
        n,d,upper=reuse(w,total,c)
        if upper<=m:
            done[p,q]=("R",h,n,d,upper)
            break
    else:
        sol=root(p,q)
        if sol is None:
            unresolved.append((p,q)); continue
        scale,total,c,cert=sol
        h=len(bases); bases.append((p,q,total,c))
        done[p,q]=("L",h,total//scale)
        payload+=varint(p)+varint(q)+encode(cert,scale)
        print("base",h,(p,q),"upper",total//scale,"M",m,"scale",scale,
              "priced cliques",len(cert),"elapsed",round(monotonic()-start,1),flush=True)

packed=base64.b85encode(zlib.compress(payload,9)).decode()
print("status",Counter(v[0] for v in done.values()),"unresolved",unresolved)
print("LP bundle: base85 length",len(packed),"raw SHA256",sha256(payload).hexdigest())
if 0<len(packed)<=12000: print("BUNDLE",packed)
print("minimum exclusion margins",sorted((M(p,q)-v[-1],p,q,v[-1],M(p,q)) for (p,q),v in done.items())[:12])
print("recipe digest",sha256(repr(sorted(done.items())).encode()).hexdigest(),
      "elapsed",round(monotonic()-start,1))
```
