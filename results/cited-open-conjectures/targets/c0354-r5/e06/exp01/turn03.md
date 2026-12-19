```python
from math import comb
from functools import lru_cache
from collections import Counter
import hashlib, struct, random
import numpy as np

def L(a,r): return sum(comb(a,j) for j in range(r+1))
def prod(p,q): return tuple(2*L(p+2*i,i)*L(q+8-2*i,4-i) for i in range(5))
@lru_cache(None)
def M(p,q): return max(prod(p,q))
pr=np.array([[(w&((1<<k)-1)).bit_count() for w in range(512)] for k in range(10)],dtype=np.int16)
D=np.maximum.reduce([x[:,None]+x[None,:]-k for k,x in enumerate(pr)])
T=[(u,w,c) for u in range(5) for c in range(5-u) for w in range(512)
   if D[w,w]>=max(2*u,2*c+2*w.bit_count()-9)]
U,W,C=np.array(T,dtype=np.int16).T
Z=C+pr[9,W]
G=D[W[:,None],W[None,:]]<np.maximum(U[:,None]+U[None,:],Z[:,None]+Z[None,:]-9)
anc=sorted(np.flatnonzero(U+C==4),key=lambda j:T[j][1])
assert [T[j] for j in anc]==[(k//2,(1<<k)-1,4-k//2) for k in range(10)]
assert not G.diagonal().any()
@lru_cache(None)
def B(p): return tuple(comb(p,u) for u in range(5))
def forced(p,q,k):
    return 0 if k<0 else B(p)[k//2]*B(q)[4-k//2]
def ids(p,q,k):
    ok=(U+C<4)&(U<=p)&(C<=q)
    if k>=0: ok &= ~G[anc[k]]
    return np.flatnonzero(ok)
def bitrows(g):
    return [int.from_bytes(b,'little') for b in np.packbits(g,axis=1,bitorder='little')]
def instance(p,q,k):
    h=ids(p,q,k)
    g=G[np.ix_(h,h)]
    tw={}
    for i,b in enumerate(bitrows(g)): tw.setdefault(b,[]).append(i)
    groups=list(tw.values())
    reps=[v[0] for v in groups]
    weights=[sum(B(p)[T[h[i]][0]]*B(q)[T[h[i]][2]] for i in row) for row in groups]
    return g[np.ix_(reps,reps)],weights
def peel(g,w,mode):
    deg=g.sum(axis=1).tolist()
    rng=random.Random(mode)
    if mode==0: score=[(d,i) for i,d in enumerate(deg)]
    elif mode==1: score=[(-v,d,i) for i,(v,d) in enumerate(zip(w,deg))]
    elif mode==2: score=[(10**12*d//v,i) for i,(v,d) in enumerate(zip(w,deg))]
    elif mode==3: score=[(-d,-v,i) for i,(v,d) in enumerate(zip(w,deg))]
    else:
        z=mode-4
        a,b=((1,1),(2,1),(1,2),(3,2),(2,3),(1,0),(0,1))[z%7]
        j=1+(z//7)%12
        score=[((d+1)**a*(256+j*rng.randrange(16))*10**12//v**b,i)
               for i,(v,d) in enumerate(zip(w,deg))]
    order=sorted(range(len(w)),key=score.__getitem__)
    adj=bitrows(g[np.ix_(order,order)])
    rem=[w[v] for v in order]
    live=(1<<len(w))-1
    cv=[]
    while live:
        cand=live
        chosen=[]
        while cand:
            b=cand&-cand
            v=b.bit_length()-1
            chosen.append(v)
            cand &= adj[v]
        t=min(rem[i] for i in chosen)
        for i in chosen:
            rem[i]-=t
            if rem[i]==0: live ^= 1<<i
        cv.append((t,tuple(order[i] for i in chosen)))
    return cv
def verify(g,w,cv):
    seen=[0]*len(w)
    blob=bytearray()
    for a,h in cv:
        assert a>0
        blob+=struct.pack('<QH',a,len(h))+struct.pack('<'+'H'*len(h),*h)
        for j,i in enumerate(h):
            assert all(g[i,k] for k in h[:j])
            seen[i]+=a
    assert seen==w
    return sum(a for a,h in cv),len(cv),hashlib.sha256(blob).hexdigest()

for p,q in [(2,2),(2,3)]:
    for k in range(-1,10):
        a=forced(p,q,k)
        if k>=0 and not a: continue
        g,w=instance(p,q,k)
        best=(sum(w)+1,-1)
        for mode in range(300):
            cv=peel(g,w,mode)
            val=sum(t for t,h in cv)
            if val<best[0]: best=(val,mode); bcv=cv
            if val+a<=M(p,q): break
        print("cover (p,q,k), anchor, mode, (residual cost, terms, digest), M:",
              (p,q,k),a,best[1],verify(g,w,bcv),M(p,q),flush=True)

coeff=(512,260,92,20)
def res(p,q): return sum(a*comb(p+q,j) for j,a in enumerate(coeff))
def fd(f,n):
    v=[f(n+j) for j in range(5)]
    out=[]
    while v:
        out.append(v[0]); v=[b-a for a,b in zip(v,v[1:])]
    return out
Q=next(q for q in range(1,1000) if min(fd(lambda x:comb(x+8,4)-res(x,x),q))>0)
print("exact residual tail threshold and Newton coefficients:",Q,
      fd(lambda x:comb(x+8,4)-res(x,x),Q))
prof={}
for k in range(-1,10):
    prof[k]=Counter((T[i][0],T[i][2]) for i in ids(4,4,k))
assert all(prof[-1][u,c]==coeff[u+c] for u,c in prof[-1])
def total(p,q,k):
    b,d=B(p),B(q)
    return forced(p,q,k)+sum(n*b[u]*d[c] for (u,c),n in prof[k].items())

def rect(k,a,b,c,d,cert,todo):
    b=min(b,d); c=max(c,a)
    if a>b or c>d or (k>=0 and not forced(b,d,k)): return
    if total(b,d,k)<=M(a,c): cert.append((a,b,c,d))
    elif a==b and c==d: todo.append((a,c))
    elif b-a>=d-c:
        m=(a+b)//2
        rect(k,a,m,c,d,cert,todo); rect(k,m+1,b,c,d,cert,todo)
    else:
        m=(c+d)//2
        rect(k,a,b,c,m,cert,todo); rect(k,a,b,m+1,d,cert,todo)
for k in range(-1,10):
    cert=[];todo=[]
    rect(k,1,Q-1,1,Q-1,cert,todo)
    print("raw (k, rectangles, uncovered, max p, max q, first 8):",
          k,len(cert),len(todo),max((p for p,q in todo),default=0),
          max((q for p,q in todo),default=0),sorted(todo)[:8],flush=True)
```
