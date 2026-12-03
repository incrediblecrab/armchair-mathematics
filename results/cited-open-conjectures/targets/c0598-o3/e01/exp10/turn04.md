```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Strengthen the test: allow an independent signature mask even INSIDE
# each bank. A d=2 path persists at every d>=2. For capture certificates,
# use triangle signatures realizable in ANY dimension, not just d=2.
start=time.monotonic()
pairs=list(combinations_with_replacement(range(4),2))
edges=list(combinations(range(4),2))
def var(i,j,s):
    return 1+6*pairs.index(tuple(sorted((i,j))))+s
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def rowbits(r):
    return int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little")

def signatures(d):
    v=np.array(list(product(range(3),repeat=d)),dtype=np.int16)
    u,w=np.repeat(v,len(v),axis=0),np.tile(v,(len(v),1))
    p=np.stack((u,(u+w)%3,(u+2*w)%3,w),axis=1)
    eq=(p[:,None]==p[None,:]).all(axis=-1)
    return (eq*np.array([1,2,4,8],dtype=np.uint8)).sum(-1).astype('uint8')
enc={0:0,1:1,2:2,4:3,8:4,15:5}
s1=signatures(1)
scalar={(int(s1[0,x]),int(s1[0,y]),int(s1[x,y])) for x,y in product(range(9),repeat=2)}
T=scalar.copy()
while True:
    nxt={(a&d,b&e,c&f) for a,b,c in T for d,e,f in scalar}
    if nxt==T: break
    T=nxt
tri=[[ (enc[b],enc[c]) for a,b,c in T if enc[a]==s] for s in range(6)]
print("dimension-stable triangle types",len(T),flush=True)

# cover[t,m] iff satellites at relative signature t in one bank see
# every vertex of a second bank with cross mask m.
cover=[[all(((m>>b)|(m>>c))&1 for b,c in tri[t]) for m in range(64)]
       for t in range(6)]
# For robber r in i and cop destination y in j, of relative type t:
# every within-i reply must be adjacent to y, and every cross-to-j
# reply must be in N[y]. Other two cops stay on the other two hubs.
def quick(t,m,l,h):
    return all((not ((l|32)>>b&1) or (m>>c&1)) and
               (not (m>>b&1) or ((h|32)>>c&1)) for b,c in tri[t])
from functools import lru_cache
@lru_cache(None)
def quicktype(m,l,h):
    return next((t for t in range(6) if quick(t,m,l,h)),None)

s2=signatures(2)
S=np.vectorize(enc.__getitem__,otypes=[np.uint8])(s2)
N=81
rows=[[rowbits(r) for r in ((m>>S)&1)] for m in range(64)]
rep=[int(np.flatnonzero(S[0]==s)[0]) for s in range(6)]
T4=np.empty((N,N,N,6),dtype=np.uint8)
T4[...,0]=S[0,:,None,None]; T4[...,1]=S[0,None,:,None]; T4[...,2]=S[0,None,None,:]
T4[...,3]=S[:,:,None]; T4[...,4]=S[:,None,:]; T4[...,5]=S[None,:,:]
U=np.unique((T4.astype(np.int32)*(8**np.arange(6,dtype=np.int32))).sum(-1))
T4=((U[:,None]>>(3*np.arange(6)))&7).tolist()
sv=Solver(name="g4")
for i in range(4): sv.add_clause([-var(i,i,5)])
for i,j in edges:
    vs=[var(i,j,s) for s in range(6)]
    sv.add_clause(vs)  # empty pair: switch its hub to the robber's hub
    sv.add_clause([-a for a in vs])  # complete pair: park on its endpoints
    sv.add_clause([-var(b,b,s) for b in (i,j) for s in range(5)])
for t in T4:
    vs=[var(i,j,s) for (i,j),s in zip(edges,t)]
    for a,b in [(0,5),(1,4),(2,3)]:
        sv.add_clause([-v if k in (a,b) else v for k,v in enumerate(vs)])

perms=list(permutations(range(4)))
trans=[]
for p,q in product(perms,repeat=2):
    trans.append([0]+[var(p[i],p[j],q[s-1]+1 if 1<=s<=4 else s)
                      for i,j in pairs for s in range(6)])
def exclude(clause):
    pos=[v for v in clause if v>0]; neg=[-v for v in clause if v<0]
    for c in {tuple(sorted([f[v] for v in pos]+[-f[v] for v in neg])) for f in trans}:
        sv.add_clause(c)
def exact(i,j,m):
    return [(-1 if m>>s&1 else 1)*var(i,j,s) for s in range(6 if i!=j else 5)]
def get(m,i,j):
    return m[pairs.index(tuple(sorted((i,j))))]

def p6(m):
    adj=[0]*328
    reps=[]
    for i in range(4):
        b=4+81*i
        adj[i]=(15^(1<<i))|(((1<<81)-1)<<b)
        x=get(m,i,i)
        adj[b:b+81]=[(1<<i)|(r<<b) for r in rows[x]]
        reps.append((i,b))
        reps.extend((b,b+rep[s]) for s in bits(x))
    for i,j in edges:
        a,b=4+81*i,4+81*j
        x=get(m,i,j)
        reps.append((i,j))
        for k,r in enumerate(rows[x]):
            adj[a+k]|=r<<b; adj[b+k]|=r<<a
        reps.extend((a,b+rep[s]) for s in bits(x))
    for c,d in reps:
        out=~(adj[c]|adj[d])
        L=[(b,adj[b]&out) for b in bits(adj[c]&~(adj[d]|(1<<d))) if adj[b]&out]
        R=[(e,adj[e]&out) for e in bits(adj[d]&~(adj[c]|(1<<c))) if adj[e]&out]
        for b,A in L:
            for e,F in R:
                if adj[b]>>e&1: continue
                ff=F&~adj[b]
                if not ff: continue
                for a in bits(A&~adj[e]):
                    fs=ff&~adj[a]
                    if fs:
                        w=(a,b,c,d,e,next(bits(fs)))
                        assert len(set(w))==6 and all(((adj[w[i]]>>w[j])&1)==(j==i+1)
                                                       for i,j in combinations(range(6),2))
                        return w
    return None

def obstruction(m):
    for i in range(4):
        js=[j for j in range(4) if j!=i]
        for t in range(6):
            if all(cover[t][get(m,i,j)] for j in js):
                c=[]
                for j in js:
                    a=get(m,i,j)
                    for s in range(6):
                        if (a>>s)&1 and cover[t][a^(1<<s)]: a^=1<<s
                    c.extend(-var(i,j,s) for s in bits(a))
                return "dominating triple",c
        for j in js:
            a,l,h=get(m,i,j),get(m,i,i),get(m,j,j)
            t=quicktype(a,l,h)
            if t is not None:
                # The certificate persists if i loses or j gains edges.
                for s in range(5):
                    if not(l>>s&1) and quick(t,a,l|(1<<s),h): l|=1<<s
                    if h>>s&1 and quick(t,a,l,h^(1<<s)): h^=1<<s
                return "local hub win",exact(i,j,a)+[var(i,i,s) for s in bits(31^l)]+[-var(j,j,s) for s in bits(h)]
    w=p6(m)
    if w is not None:
        c=set()
        for i,j in combinations(range(6),2):
            if min(w[i],w[j])<4: continue
            b,x=divmod(w[i]-4,81); h,y=divmod(w[j]-4,81)
            v=var(b,h,int(S[x,y]))
            c.add(-v if j==i+1 else v)
        assert not any(-v in c for v in c)
        return "explicit P6",c
    return None,None

cnt=Counter()
unresolved=[]
while time.monotonic()-start<245 and len(unresolved)<8:
    if not sv.solve():
        print("EXHAUSTED all models; exclusions",dict(cnt),"unresolved",unresolved,flush=True)
        break
    model=set(sv.get_model())
    m=tuple(sum(1<<s for s in range(6) if var(i,j,s) in model) for i,j in pairs)
    why,cl=obstruction(m)
    if why is None:
        unresolved.append(m)
        print("P6-free at d=2, outside short capture certificates:",m,flush=True)
        cl=sum((exact(i,j,a) for (i,j),a in zip(pairs,m)),[])
        why="unresolved orbit"
    cnt[why]+=1
    exclude(cl)
else:
    print("partial search; exclusions",dict(cnt),"unresolved",unresolved,flush=True)
print("mask order",pairs,"elapsed",round(time.monotonic()-start,1),flush=True)
```
