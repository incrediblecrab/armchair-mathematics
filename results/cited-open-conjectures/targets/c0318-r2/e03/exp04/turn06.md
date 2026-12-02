```python
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

n = 15
def edge(a,b):
    return tuple(sorted((a,b)))
D = sorted({edge(a,(a+d)%n) for a in range(n) for d in (2,3)})
B = {p:1<<i for i,p in enumerate(D)}
def bits(A):
    while A:
        z=A&-A
        yield z.bit_length()-1
        A-=z
def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b
def rotate(P,r):
    return sum(B[edge((a+r)%n,(b+r)%n)] for a,b in P)
def unpack(A):
    return [D[i] for i in bits(A)]
@cache
def triang(a,b):
    if b-a<=2:
        return np.zeros(1,dtype=np.uint32)
    return np.concatenate([(triang(a,j)[:,None] | triang(j,b)[None,:] |
                            np.uint32(B.get((a,j),0)|B.get((j,b),0))).ravel()
                           for j in range(a+1,b)])
T=triang(0,n-1)
def columns(T):
    return [int.from_bytes(np.packbits((T&b)!=0,bitorder="little").tobytes(),"little")
            for b in B.values()]
S=T[(T&B[0,2])!=0]; X=T[(T&B[0,2])==0]
sc=columns(S); xc=columns(X)
sf=(1<<len(S))-1; xf=(1<<len(X))-1
assert len(S)==comb(24,12)//13 and len(T)==comb(26,13)//14

orbits=set()
for h in (2,3,4):
    for P in combinations(D,h):
        if any(cross(p,q) for p,q in combinations(P,2)):
            continue
        O=tuple(sorted({rotate(P,r) for r in (0,5,10)}))
        if all(a&b for a,b in combinations(O,2)):
            orbits.add(O)
os=[]; ext=[]; loss=[]; env=[]; inert=0
for O in sorted(orbits):
    u=v=0; e=xf
    for A in O:
        o=xf; hs=hx=0
        for i in bits(A):
            o &= xc[i]
            hs |= sc[i]
            hx |= xc[i]
        u |= o
        v |= sf^hs
        e &= hx
    if not u:
        assert not v
        inert+=1
        continue
    assert not (u&~e)
    os.append(O); ext.append(u); loss.append(v); env.append(e)
N=len(os)
yc=[v.bit_count() for v in loss]
single=max((ext[i].bit_count()-yc[i],i) for i in range(N))
threshold,champ=single
winner=(threshold,ext[champ].bit_count(),yc[champ],(champ,))
active=sum(1<<i for i in range(N) if env[i].bit_count()-yc[i]>threshold)
adj=[0]*N
comparable=0
for i in bits(active):
    for j in bits(active & ((1<<i)-1)):
        if not all(os[i][0]&p for p in os[j]):
            continue
        # If both orbits are selected and one refines the other, deleting
        # the finer orbit changes neither the outsiders nor the star loss.
        if any((p&os[i][0]) in (p,os[i][0]) for p in os[j]):
            comparable+=1
            continue
        adj[i]|=1<<j
        adj[j]|=1<<i
print("inert orbits with x=y=0, best single active gain, envelope survivors, redundant pairs:",
      inert,threshold,active.bit_count(),comparable,flush=True)
while active:
    ub={}
    dead=0
    for i in bits(active):
        u=ext[i]
        for j in bits(adj[i]):
            u |= ext[j]
        ub[i]=u.bit_count()
        if ub[i]-yc[i]<=threshold:
            dead|=1<<i
    active &= ~dead
    for i in bits(active):
        adj[i] &= active
    cut=0
    for i in bits(active):
        for j in bits(adj[i]&((1<<i)-1)):
            y=(loss[i]|loss[j]).bit_count()
            if min(ub[i],ub[j])-y<=threshold or (env[i]&env[j]).bit_count()-y<=threshold:
                adj[i]^=1<<j; adj[j]^=1<<i; cut+=1
    print("peel: deleted vertices, removed edges, remaining vertices and edges:",
          dead.bit_count(),cut,active.bit_count(),sum(adj[i].bit_count() for i in bits(active))//2,
          flush=True)
    if not dead and not cut:
        break

deadline=monotonic()+120
nodes=0
class Cap(Exception): pass
def dfs(cand,u,v,path):
    global winner,nodes
    nodes+=1
    if nodes%128==0 and monotonic()>deadline:
        raise Cap
    if path:
        x=u.bit_count(); y=v.bit_count()
        if x-y>winner[0]:
            winner=(x-y,x,y,path)
    if not cand:
        return
    pool=u
    for i in bits(cand):
        pool |= ext[i]
    cap=pool.bit_count()
    if cap-v.bit_count()<=winner[0]:
        return
    while cand:
        z=cand&-cand; cand-=z; i=z.bit_length()-1
        v1=v|loss[i]
        if cap-v1.bit_count()>winner[0]:
            dfs(cand&adj[i],u|ext[i],v1,path+(i,))
try:
    dfs(active,0,0,())
    exact=True
except Cap:
    exact=False
print("n=15 active unions: exact maximum established, nodes, gain,x,y,orbit seeds:",
      exact,nodes,*winner[:3],[unpack(os[i][0]) for i in winner[3]])
```
