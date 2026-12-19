```python
from math import comb
from functools import cache
from hashlib import sha256
from collections import Counter
import numpy as np
import sympy as sp

p,e=sp.symbols("p e")
def B(z,j):
    return sp.prod(z-i for i in range(j))/sp.factorial(j)
def L(z,h):
    return sum(B(z,j) for j in range(h+1))
for a in range(1,5):
    k=5-a; d=p+2*a; A=L(d,a); T=L(d-2,a-1)
    R=L(e-1,k-1)/B(e-1,k-1)
    scaled=e*(2*T*L(e+1,k)-2*A*L(e-1,k-1))/B(e,k)
    assert sp.cancel(scaled-2*T*(e-2*k)-2*k*(4*T-A)*R)==0
    assert sp.cancel(A-4*T-(p-1)*B(d-2,a-1)/a)==0
    assert sp.cancel(2*T-L(d-1,a-1)-B(d-2,a-1))==0
print("Scaled-gap identity, sign of R coefficient, and positive-part slope bound: 4/4 exact.")

bud=(512,260,260,92,72,92,20,16,16,20)
ij=[(h-j,j) for h in range(4) for j in range(h+1)]
@cache
def ball(p,h): return sum(comb(p+2*h,i) for i in range(h+1))
def M(p,q): return 2*max(ball(p,h)*ball(q,4-h) for h in range(5))
C=[tuple(comb(v,i) for i in range(4)) for v in range(767)]
pairs=[(p,q) for p in range(1,767) for q in range(1,p+1)
       if sum(b*C[p-1][i]*C[q-1][j] for b,(i,j) in zip(bud,ij))>M(p,q)]
assert len(pairs)==486

P=np.array([[(v>>(9-t)).bit_count() for t in range(10)] for v in range(512)],dtype=np.int16)
H=np.maximum.reduce([P[:,t,None]+P[None,:,t]-t for t in range(10)])
Z=9-P[:,9,None]-P[None,:,9]+H
V=[(u,i,j) for u in range(512) for i in range(4) for j in range(4-i)
   if 2*i<=H[u,u] and 2*j<=Z[u,u]]
v,i,j=np.array(V).T
G=((i[:,None]+i>H[v[:,None],v]) | (j[:,None]+j>Z[v[:,None],v]) |
   ((v[:,None]==v)&(np.maximum(i[:,None],i)+np.maximum(j[:,None],j)>3)))
classes={}
for h,row in enumerate(np.packbits(G,axis=1)): classes.setdefault(row.tobytes(),[]).append(h)
classes=list(classes.values()); reps=[c[0] for c in classes]
G=G[np.ix_(reps,reps)]
def masks(A):
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(A,axis=1,bitorder="little")]
N=len(G); adj=masks(G); dg=[r.bit_count() for r in adj]
assert (len(V),N,sum(dg)//2)==(1388,1057,108801)
def weights(p,q):
    return [sum(comb(p,V[h][1])*comb(q,V[h][2]) for h in c) for c in classes]

# Seek a short replay rule: ascending vertex ID for generic ties, and
# a small modular permutation only where the generic bound misses M.
def cover(w,mode,mult):
    rank=[mult*v%1061 for v in range(N)]
    seed=sorted(range(N),key=lambda v:(dg[v],rank[v]))
    order=sorted(range(N),key=lambda v:(-w[v],dg[v] if mode==0 else 0,rank[v]))
    inv=[0]*N
    for j,u in enumerate(order): inv[u]=j
    adjord=masks(G[np.ix_(order,order)])
    rem=[w[u] for u in order]
    active=sum(1<<j for j,z in enumerate(rem) if z)
    cert=[]
    for u in seed:
        j=inv[u]
        while rem[j]:
            clique=[j]; cand=adjord[j]&active
            while cand:
                l=(cand&-cand).bit_length()-1
                clique.append(l); cand&=adjord[l]
            z=min(rem[l] for l in clique)
            for l in clique:
                rem[l]-=z
                if rem[l]==0: active^=1<<l
            cert.append((tuple(order[l] for l in clique),z))
    assert active==0
    return cert

def verify(w,cert):
    got=[0]*N
    for vs,z in cert:
        assert z>0
        seen=0
        for u in vs:
            assert seen & ~adj[u]==0
            seen|=1<<u
            got[u]+=z
    assert got==w
    return sum(z for vs,z in cert)

hist=Counter(); exceptions=[]; fail=[]; gaps=[]; digest=sha256()
for p,q in pairs:
    w=weights(p,q); m=M(p,q)
    def choices():
        yield 0,1
        for mult in range(1,1061):
            yield 1,mult
            if mult>1: yield 0,mult
    for mode,mult in choices():
        cert=cover(w,mode,mult); cost=sum(z for _,z in cert)
        if cost>m: continue
        assert verify(w,cert)==cost
        digest.update(f"{p},{q},{mode},{mult}\n".encode())
        for vs,z in cert:
            digest.update((str(z)+":"+','.join(map(str,vs))+"\n").encode())
        gaps.append((m-cost,p,q,cost,m))
        hist[mode,mult]+=1
        if (mode,mult)!=(0,1): exceptions.append((p,q,mode,mult,cost,m))
        break
    else: fail.append((p,q))
print("compact recipe counts:",sorted(hist.items()))
print("exceptions to plain vertex-ID rule:",exceptions)
print("uncertified:",fail,"smallest margins:",sorted(gaps)[:6])
print("SHA256 of full strictly deterministic cover transcript:",digest.hexdigest())
```
