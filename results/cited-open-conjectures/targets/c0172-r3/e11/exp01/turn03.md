```python
import itertools as it, time
from collections import deque
import numpy as np
t0=time.monotonic()
def cap(m): return 15 if m.bit_count()>=3 else m
def add(m,c): return cap(m | 1<<c)
def masks(c): return sorted({15}|{add(1<<c,d) for d in range(4)})
V=[(x,r,s,t) for x in range(4) for r in range(4) for s in masks(r) for t in masks(x)]
I={v:i for i,v in enumerate(V)}
n=len(V)
acts=[]
for p in it.permutations(range(4)):
    pm=[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)]
    acts.append(np.array([I[p[x],p[r],pm[s],pm[t]] for x,r,s,t in V]))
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
    start=pack(W[reps]); pools[0].append((start,""))
    Q=deque([(0,start,"")]); num=0
    while Q:
        k,a,w=Q.popleft()
        if not any(v is a for v,_ in pools[k]): continue
        num+=1
        b=pack(full(a))
        for i,(dk,l) in enumerate(letters):
            j=min(3,k+dk); v=mul(l,b)
            if any(le(o,v) for o,_ in pools[j]): continue
            word="CR123"[i]+w
            pools[j]=[(o,u) for o,u in pools[j] if not le(v,o)]+[(v,word)]
            Q.append((j,v,word))
    return pools,num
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
for depth in range(10):
    P,N=paths(E)
    F=[np.bitwise_and.reduce([wrap(a) for a,w in p]) for p in P[1:]]
    print("depth",depth,"path minima",list(map(len,P)),"expanded",N,
          "common sizes",[int(e.sum()) for e in F],
          "seconds",round(time.monotonic()-t0,2),flush=True)
    if E and all(le(e,f) for e,f in zip(E,F)): break
    E=F if not E else [e&f for e,f in zip(E,F)]
else: raise RuntimeError("no excursion invariant")

# Probe a stronger sufficient interface: choose three link vertices,
# color them 0,1,2 cyclically, color the hub 3. Between successive
# chosen vertices use any ordinary word, then enter the next marked
# vertex by a C move. Relabel the end by (0 1 2)^-1.
idx=[i for i,(x,r,s,t) in enumerate(V) if x==0 and s&8]
rot=(1,2,0,3)
def rotm(s): return sum(1<<rot[c] for c in range(4) if s>>c&1)
target=[I[rot[x],rot[r],rotm(s),rotm(t)] for x,r,s,t in (V[i] for i in idx)]
M=np.zeros((n,n),bool)
for i,(x,r,s,t) in enumerate(V):
    if add(s,1)==15:
        M[i]=W[I[1,r,add(add(1<<x,r),3),add(t,1)]]
M=M[:,target]
segs=[]
for k,pool in enumerate(P):
    bag=[]
    for a,w in pool:
        v=pack(full(a)[idx].astype(bool) @ M)
        if any(le(o,v) for o,_ in bag): continue
        bag=[(o,z) for o,z in bag if not le(v,o)]+[(v,w)]
    segs.append(bag)
    common=np.bitwise_and.reduce([v for v,w in bag])
    print("rim progress",k,"segment minima",len(bag),"common entries",
          int(np.unpackbits(common).sum()),"least entries",
          min(int(np.unpackbits(v).sum()) for v,w in bag))
def mat(a): return np.unpackbits(a,axis=1,count=len(idx),bitorder="little").astype(bool)
commons=[mat(np.bitwise_and.reduce([v for v,w in bag])) for bag in segs]
legal=[q for q in it.product(range(4),repeat=3) if sum(q)>=3]
ok=[q for q in legal if np.any((commons[q[0]]@commons[q[1]]) & commons[q[2]].T)]
print("marked interface states",len(idx),"common triple closures",len(ok),"of",len(legal),
      "missing",[q for q in legal if q not in ok],flush=True)
```
