```python
from math import comb
from functools import lru_cache
from collections import Counter
import hashlib, random
import numpy as np

def L(a,r): return sum(comb(a,j) for j in range(r+1))
def P(p,q,i): return 2*L(p+2*i,i)*L(q+8-2*i,4-i)
@lru_cache(None)
def M(p,q): return max(P(p,q,i) for i in range(5))
pr=np.array([[(w&((1<<k)-1)).bit_count() for w in range(512)] for k in range(10)],dtype=np.int16)
D=np.maximum.reduce([x[:,None]+x[None,:]-k for k,x in enumerate(pr)])
T=[(u,w,c) for u in range(5) for c in range(5-u) for w in range(512)
   if D[w,w]>=max(2*u,2*c+2*w.bit_count()-9)]
U,W,C=np.array(T,dtype=np.int16).T
Z=C+pr[9,W]
G=D[W[:,None],W[None,:]]<np.maximum(U[:,None]+U[None,:],Z[:,None]+Z[None,:]-9)
anc=sorted(np.flatnonzero(U+C==4),key=lambda j:T[j][1])
assert not G.diagonal().any()
assert all(bool(G[anc[k],anc[l]])==(abs(k-l)>1) for k in range(10) for l in range(10))
def fd(vals):
    v=list(vals); out=[]
    while v:
        out.append(v[0]); v=[b-a for a,b in zip(v,v[1:])]
    return out
def coeff2(f):
    a=[fd(f(p,q) for q in range(5)) for p in range(5)]
    return [fd(r[i] for r in a) for i in range(5)]
for k in range(9):
    u=k//2;c=4-u
    cnt=Counter((T[j][0],T[j][2]) for j in np.flatnonzero(~(G[anc[k]]|G[anc[k+1]])))
    def neighborhood(p,q):
        return sum(t*comb(p,v)*comb(q,d) for (v,d),t in cnt.items())
    def N(p,q):
        if not k%2: return P(p,q,u)
        A=p+2*u+1;B=q+2*c-1
        return L(A,u)*L(B,c)+L(A,u+1)*L(B,c-1)
    co=coeff2(lambda p,q:N(p,q)-neighborhood(p,q))
    assert min(map(min,co))>=0
    if k%2:
        for p in range(5):
            for q in range(5):
                A=p+2*u+1;B=q+2*c-1
                assert (u+1)*(N(p,q)-P(p,q,u))==comb(A-1,u)*((p-1)*L(B,c-1)-(u+1)*comb(B,c))
                assert c*(N(p,q)-P(p,q,u+1))==comb(B-1,c-1)*((q-1)*L(A,u)-c*comb(A,u+1))
        assert min(fd(c*comb(q+2*c-1,c)-q*L(q+2*c-1,c-1) for q in range(5)))>=0
        assert min(fd((u+1)*comb(p+2*u+1,u+1)-p*L(p+2*u+1,u) for p in range(5)))>=0
    print("neighbor cap excess, nonzero Newton coefficients (p-order,q-order,value):",k,
          [(a,b,co[b][a]) for a in range(5) for b in range(5) if co[b][a]],flush=True)

uc=[(u,c) for u in range(4) for c in range(4-u)]
@lru_cache(None)
def mon(p,q): return np.array([comb(p,u)*comb(q,c) for u,c in uc],dtype=np.int64)
def anchor(p,q,k): return comb(p,k//2)*comb(q,4-k//2) if k>=0 else 0
def ids(p,q,k):
    ok=(U+C<4)&(U<=p)&(C<=q)
    if k>=0: ok &= ~G[anc[k]]
    return np.flatnonzero(ok)
def bitrows(g): return [int.from_bytes(b,'little') for b in np.packbits(g,axis=1,bitorder='little')]
def profile(h): return np.array([np.count_nonzero((U[h]==u)&(C[h]==c)) for u,c in uc],dtype=np.int64)
raw={k:profile(ids(3,3,k)) for k in range(-1,10)}
@lru_cache(None)
def graph(pcap,qcap,k):
    h=ids(pcap,qcap,k)
    g=G[np.ix_(h,h)]
    tw={}
    for i,b in enumerate(bitrows(g)): tw.setdefault(b,[]).append(i)
    groups=list(tw.values())
    reps=[v[0] for v in groups]
    g=g[np.ix_(reps,reps)]
    H=np.array([profile(h[v]) for v in groups])
    return g,H,g.sum(axis=1).tolist(),bitrows(g)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m^=b
def cover(p,q,k,mode,emit=False):
    g,H,deg,grows=graph(min(3,p),min(3,q),k)
    w=(H@mon(p,q)).tolist()
    rng=random.Random(mode)
    if mode==0: score=deg
    elif mode==1: score=[(-v,d) for v,d in zip(w,deg)]
    elif mode==2: score=[10**12*d//v for v,d in zip(w,deg)]
    elif mode==3: score=[(-d,-v) for d,v in zip(deg,w)]
    else:
        z=mode-4;a,b=((1,1),(2,1),(1,2),(3,2),(2,3),(1,0),(0,1))[z%7];j=1+z//7%12
        score=[(d+1)**a*(256+j*rng.randrange(16))*10**12//v**b for d,v in zip(deg,w)]
    order=sorted(range(len(w)),key=score.__getitem__)
    adj=bitrows(g[np.ix_(order,order)])
    rem=[w[i] for i in order]
    live=(1<<len(w))-1; cost=0; terms=0
    if emit: chk=[0]*len(w)
    while live:
        cand=live; h=[]
        while cand:
            b=cand&-cand; i=b.bit_length()-1; h.append(i); cand &= adj[i]
        t=min(rem[i] for i in h); cost+=t; terms+=1
        used=0
        for i in h:
            rem[i]-=t
            if rem[i]==0: live^=1<<i
            if emit:
                v=order[i]
                assert used & ~grows[v]==0
                used|=1<<v;chk[v]+=t
    if emit: assert chk==w
    return cost,terms
@lru_cache(None)
def cost(p,q,k,mode): return cover(p,q,k,mode)[0]

for k in range(-1,10):
    leaves=[]; todo=[];hist=Counter()
    def rect(a,b,c,d):
        b=min(b,d);c=max(c,a)
        if a>b or c>d or (k>=0 and not anchor(b,d,k)): return
        target=M(a,c)-anchor(b,d,k)
        if int(raw[k]@mon(b,d))<=target:
            leaves.append((a,b,c,d,-1));hist['total']+=1;return
        if b-a<=6 and d-c<=6:
            modes=(0,2) if a<b or c<d else (0,2,1,39,3,7,5,6,11,18)
            for mode in modes:
                if cost(b,d,k,mode)<=target:
                    assert cover(b,d,k,mode,True)[0]<=target
                    leaves.append((a,b,c,d,mode));hist[mode]+=1;return
        if a==b and c==d:
            todo.append((a,c));return
        if b-a>=d-c:
            m=(a+b)//2;rect(a,m,c,d);rect(m+1,b,c,d)
        else:
            m=(c+d)//2;rect(a,b,c,m);rect(a,b,m+1,d)
    rect(2,619,2,619)
    # The leaf tuple regenerates the entire upper-corner cover vector.
    print("k, verified rectangle counts by generator, SHA256(sorted leaves), unresolved:",
          k,dict(hist),hashlib.sha256(repr(sorted(leaves)).encode()).hexdigest(),sorted(todo),flush=True)
```
