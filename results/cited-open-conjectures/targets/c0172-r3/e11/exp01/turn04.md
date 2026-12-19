```python
import itertools as it, time
from collections import deque, Counter
import numpy as np
start=time.monotonic()
def cap(m): return 15 if m.bit_count()>=3 else m
def add(m,c): return cap(m | 1<<c)
def masks(c): return sorted({15}|{add(1<<c,d) for d in range(4)})
V=[(x,r,s,t) for x in range(4) for r in range(4) for s in masks(r) for t in masks(x)]
I={v:i for i,v in enumerate(V)}
n=len(V)
def action(p):
    pm=[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)]
    return np.array([I[p[x],p[r],pm[s],pm[t]] for x,r,s,t in V])
acts=[action(p) for p in it.permutations(range(4))]
reps=[]; orbit=np.full(n,-1); inv=np.zeros((n,n),int)
for i in range(n):
    if orbit[i]>=0: continue
    for a in acts:
        if orbit[a[i]]<0:
            orbit[a[i]]=len(reps); inv[a[i]]=np.argsort(a)
    reps.append(i)
def pack(m): return np.packbits(m,axis=1,bitorder="little")
def full(a): return np.unpackbits(a,axis=1,count=n,bitorder="little")[orbit[:,None],inv]
def le(a,b): return not np.any(a & ~b)
def sparse(m): return [np.flatnonzero(m[i]) for i in reps]
def mul(l,b): return np.array([np.bitwise_or.reduce(b[row],axis=0) for row in l])
C,R,W=(np.zeros((n,n),np.uint8) for _ in range(3))
for i,(x,r,s,t) in enumerate(V):
    for j,(y,q,u,v) in enumerate(V):
        if (x,r)==(y,q) and u&s==u and v&t==v: W[i,j]=1
    for z in range(4):
        if add(s,z)==15: C[i,I[z,r,add(1<<x,r),add(t,z)]]=1
        if add(t,z)==15: R[i,I[x,z,add(s,z),add(1<<x,r)]]=1
def paths(E):
    letters=[(0,sparse(C)),(1,sparse(R))]+[(k,sparse(e)) for k,e in enumerate(E,1)]
    pools=[[] for _ in range(4)]
    a=pack(W[reps]); pools[0].append((a,""))
    Q=deque([(0,a,"")])
    while Q:
        k,a,w=Q.popleft()
        if not any(v is a for v,_ in pools[k]): continue
        b=pack(full(a))
        for i,(dk,l) in enumerate(letters):
            j=min(3,k+dk); v=mul(l,b)
            if any(le(o,v) for o,_ in pools[j]): continue
            word="CR123"[i]+w
            pools[j]=[(o,u) for o,u in pools[j] if not le(v,o)]+[(v,word)]
            Q.append((j,v,word))
    return pools
def wrap(a):
    rows=[np.flatnonzero(v) for v in full(a)]
    out=np.zeros((len(reps),n),np.uint8)
    for j,i in enumerate(reps):
        x,r,s,t=V[i]
        for u in range(4):
            for end in rows[I[u,r,add(1<<x,r),add(t,u)]]:
                v,q,S,T=V[end]
                if add(S,x)==15:
                    out[j]|=W[I[x,q,add(add(add(s,u),v),q),add(T,x)]]
    return full(pack(out))
E=[]
while True:
    P=paths(E)
    F=[np.bitwise_and.reduce([wrap(a) for a,w in p]) for p in P[1:]]
    if E and all(le(e,f) for e,f in zip(E,F)): break
    E=F if not E else [e&f for e,f in zip(E,F)]
print("excursion invariant",list(map(len,P)),[int(e.sum()) for e in E],flush=True)

# Compare whole realizable-word lower bounds. First test just hub=3.
rot=action((1,2,0,3))
ix=np.array([i for i,(x,r,s,t) in enumerate(V) if x==0 and s&8])
M=np.zeros((n,n),bool)
for i,(x,r,s,t) in enumerate(V):
    if add(s,1)==15: M[i]=W[I[1,r,add(add(1<<x,r),3),add(t,1)]]
M=M[:,rot[ix]]
bags=[]
for k,pool in enumerate(P):
    bag=[]
    for a,w in pool:
        v=pack(full(a)[ix].astype(bool) @ M)
        if any(le(o,v) for o,_ in bag): continue
        bag=[(o,z) for o,z in bag if not le(v,o)]+[(v,w)]
    bags.append(bag)
items=[(k,w,np.unpackbits(v,axis=1,count=len(ix),bitorder="little").astype(bool))
       for k,bag in enumerate(bags) for v,w in bag]
def pack64(a):
    return np.ascontiguousarray(pack(np.pad(a,((0,0),(0,(-a.shape[1])%64))))).view(np.uint64)
ks=np.array([k for k,w,a in items])
T=np.stack([pack64(a.T) for k,w,a in items])
fail=Counter(); passing=0; samples=[]; shortest=None; minwitness=len(ix)+1
for i,(k,w,a) in enumerate(items):
    for j,(l,z,b) in enumerate(items):
        ab=pack64(a@b)
        possible=(ks+k+l>=3)
        closed=np.any(ab[None,:,:] & T,axis=(1,2))
        passing+=int(np.sum(possible & closed))
        bad=np.flatnonzero(possible & ~closed)
        for h in bad:
            m,y,_=items[h]
            fail[k,l,m]+=1
            tri=(w,z,y)
            if len(samples)<15: samples.append(tri)
            if shortest is None or sum(map(len,tri))<sum(map(len,shortest)): shortest=tri
print("marked tables",list(map(len,bags)),"legal triples",passing+sum(fail.values()),
      "pass",passing,"fail",sum(fail.values()),"seconds",round(time.monotonic()-start,2))
print("failure progress bins",sorted(fail.items()))
print("shortest failing abstract word triple",shortest,"first failures",samples)
```
