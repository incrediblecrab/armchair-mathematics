```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np
import networkx as nx
from sympy.combinatorics import Permutation, PermutationGroup

# Co2 rows from the complete mass computation: order, centralizer,
# number of ordinary classes of generators, fixed points in degree 2300.
N = 42305421312000
R = [(1,N,1,2300),(2,743178240,1,284),(2,41287680,1,140),(2,1474560,1,52),
     (3,155520,1,41),(3,466560,1,5),(4,3096576,1,28),(4,6144,1,12),
     (4,122880,1,40),(4,73728,1,32),(4,49152,1,4),(4,1280,1,0),(4,6144,1,16),
     (5,3000,1,0),(5,600,1,10),(6,576,1,5),(6,5184,1,5),(6,5760,1,5),
     (6,3456,1,17),(6,4320,1,11),(6,288,1,7),(7,56,1,4),(8,768,1,10),
     (8,768,1,4),(8,512,1,0),(8,512,1,4),(8,64,1,2),(8,256,1,6),(9,54,1,2),
     (10,120,1,0),(10,60,1,4),(10,40,1,2),(11,11,1,1),(12,48,1,3),
     (12,96,1,1),(12,288,1,5),(12,288,1,1),(12,96,1,1),(12,48,1,1),
     (12,288,1,5),(12,864,1,1),(14,56,1,4),(14,28,2,0),(15,30,2,0),
     (15,30,1,1),(16,32,1,0),(16,32,1,2),(18,18,1,2),(20,20,1,0),
     (20,20,1,0),(23,23,2,0),(24,24,1,1),(24,24,1,1),(28,28,1,0),
     (30,30,2,0),(30,30,1,1)]
assert sum(N//c*s for d,c,s,f in R)==N
def summary(label,D):
    print(label,"D >=",D,"delta >=",Fraction(D,N),"325D-89|G| >=",325*D-89*N,
          "EXCLUDED" if 325*D>=89*N else "UNRESOLVED",flush=True)

# The degree-275 McL action has stabilizer PSU4(3). Its full
# order-15 generator class was missed. A 2-extension cannot acquire
# odd order 15, and an element of order 30 would square to order 15.
summary("Co2 / U4(3).D8: orders 11,15,23,30",
        sum(N//c*s for d,c,s,f in R if d in (11,15,23,30)))

pg=[[8,2,1,6,14,13,3,9,0,7,21,11,12,5,4,19,16,17,18,15,20,10,22,23],
    [6,1,3,2,10,5,0,7,8,11,4,9,16,13,18,15,12,21,14,20,19,17,22,23],
    [13,16,9,0,10,1,2,19,4,21,3,8,15,11,18,5,14,6,12,17,20,7,22,23],
    [21,10,14,16,8,18,12,19,4,15,1,20,6,17,2,9,3,13,5,7,11,0,23,22]]
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def image(p,w):
    return sum(1<<int(p[i]) for i in bits(w))
pol=sum(1<<i for i in (11,9,7,6,5,1,0))
code=[0]
for j in range(12):
    code += [w^(pol<<j) for w in code]
code=sorted(w|((w.bit_count()%2)<<23) for w in code)
octads=[w for w in code if w.bit_count()==8]
E=np.eye(24,dtype=np.int16)
v=4*(E[22]-E[23])
sxt=[0xc00003,0xc210,0x13040,0x60028,0x100904,0x280480]
A=-2*E
for o in sxt:
    ii=list(bits(o))
    A[np.ix_(ii,ii)]+=1
A[list(bits(sxt[0])),:]*=-1
mats=[2*E[:,p].T for p in pg]+[
    2*np.diag([-1 if (0xc00571>>i)&1 else 1 for i in range(24)]).astype(np.int16),A]
V=set()
def save(w):
    if w[22]-w[23]==4:
        V.add(tuple(map(int,w)))
for i,j in combinations(range(24),2):
    if j>=22:
        for a in (4,-4):
            for b in (4,-4):
                save(a*E[i]+b*E[j])
for o in octads:
    if o>>22==3:
        ii=list(bits(o))
        for a in range(256):
            if not a.bit_count()%2:
                w=np.zeros(24,dtype=np.int16)
                w[ii]=[-2 if a>>k&1 else 2 for k in range(8)]
                save(w)
for a in code:
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)],dtype=np.int16)
    for k in (22,23):
        u=w.copy()
        u[k]*=-3
        save(u)
def partner(u):
    return tuple(map(int,v-u))
lines=np.array(sorted(w for w in V if w<partner(w)),dtype=np.int16)
assert lines.shape==(2300,24)
ix={w:i for i,u in enumerate(lines) for w in (tuple(map(int,u)),partner(u))}
gs=[]
for a in mats:
    if np.array_equal(a@v,-2*v):
        a=-a
    W=lines@a.T
    assert np.array_equal(a@v,2*v) and not (W%2).any()
    gs.append(np.array([ix[tuple(map(int,w))] for w in W//2],dtype=np.uint16))
r=2*lines-v
adj=(r@r.T==0)
def cycles(p):
    seen=bytearray(len(p))
    cs=[]
    for i in range(len(p)):
        if not seen[i]:
            c=[]
            while not seen[i]:
                seen[i]=1
                c.append(i)
                i=int(p[i])
            cs.append(c)
    return cs
# For C_G(g)=<g>, an involution centralizer contains a conjugate of
# g precisely when the unique involution of <g> has the correct type.
rng=Random(8925)
pool=(gs+[np.argsort(g).astype(np.uint16) for g in gs])*3
wanted={11,18,20,23,24,28,30}
records={}
multiplicity=Counter((d,f) for d,c,s,f in R if d in wanted)
required=sum(multiplicity.values())
for it in range(3000):
    i,j=rng.sample(range(len(pool)),2)
    a=pool[i] if rng.randrange(2) else np.argsort(pool[i])
    p=pool[j]=pool[j][a]
    if it<100:
        continue
    cs=cycles(p)
    d=lcm(*map(len,cs))
    if d not in wanted:
        continue
    f=sum(len(c)==1 for c in cs)
    sig=(d,f,tuple(sorted((len(c),int(adj[c[0],c].sum())) for c in cs)))
    if sig in records:
        continue
    poss={(c,s) for e,c,s,b in R if e==d and b==f}
    assert len(poss)==1
    c,s=poss.pop()
    assert c==d
    invfix=None if d%2 else sum(len(c) for c in cs if (d//2)%len(c)==0)
    assert invfix in (None,52,140,284)
    records[sig]=(d,f,s,invfix,N//c*s)
    if len(records)==required:
        break
assert all(k<=multiplicity[t] for t,k in Counter((r[0],r[1]) for r in records.values()).items())
print("Cyclic centralizer witnesses (order,fix,ordinary splits,fix of involution,mass):",
      sorted(records.values()),flush=True)
for f in (284,140,52):
    D=sum(m for d,b,s,t,m in records.values() if t!=f)
    summary(("Co2 / C(t), t has fixed-point count",f),D)

# Reconstruct HS:2 from the HS graph. The additional generator is the
# automorphism of the hexad design induced by exchanging letters 22,23.
hexads=sorted(w&((1<<22)-1) for w in octads if w>>22==3)
s=pg[-1]
outer=bytes([0]+[1+s[i] for i in range(22)]+[23+hexads.index(image(s,w)) for w in hexads])
hshex=[
'00090302070f0e040a0108160c0d06051411121310150b511a50184f3334365421205d3856252639573b2b2a585e3c2f3032311c1d531e5c23273a292e3d5a3f5f414b4443464563624e4a424c61491b19175b351f5524282c593e5237222d40604d4847',
'00070204030b060108090c050a110e13100d160f151412171f192f2a1c1d2d182021222e4f54595258531b2b301e231a2c50513f414348494062615f4442603338343d353c5b5e5c36375d4d4c4b4e24313227292557565528265a45474a463b3e3a3963',
'000e110a010b02031405160409100c13060f070d12150819521f3d5e343859511e23372b335c2d17305035582e20535d2c21185756273e31283229393a265543613f49604e4d62414b40424763464a5b2f2a4f1d361c541b221a3c3b245a254c48445f45',
'3101045d025406225c602342434d4c521b1812135f35363411191a103f204b5b1d51070a2425263a3b632c3c2a5e58484e00323317151638373927282b3d3e1c4f500b0c444645572f495a1e0e0d304041210f53055655472e594a1f08032d1409616229']
hs=[bytes.fromhex(x) for x in hshex]
P=PermutationGroup([Permutation(list(g)) for g in hs+[outer]])
h=int(P.order())
assert h==88704000
graph=[0]*100
def join(i,j):
    graph[i]|=1<<j
    graph[j]|=1<<i
for j in range(1,23):
    join(0,j)
for j,w in enumerate(hexads,23):
    for i in bits(w):
        join(1+i,j)
    for k in range(23,j):
        if not(w&hexads[k-23]):
            join(k,j)
assert all(all(image(g,w)==graph[g[i]] for i,w in enumerate(graph)) for g in hs+[outer])
Id=bytes(range(100))
def tab(p):
    return p+bytes(range(len(p),256))
def power(cs,e):
    y=bytearray(100)
    for c in cs:
        for i,k in enumerate(c):
            y[k]=c[(i+e)%len(c)]
    return bytes(y)
def colors(cs):
    masks=[sum(1<<i for i in c) for c in cs]
    return [(len(c),tuple(sorted((len(t),(graph[c[0]]&w).bit_count()) for t,w in zip(cs,masks))))
            for c in cs]
def chain(cs,cols):
    mult=Counter()
    for c,k in zip(cs,cols):
        mult[k]+=len(c)
    perm=sorted(zip(cs,cols),key=lambda a:(mult[a[1]]/min(len(a[0]),6),-len(a[0])))
    seq=[(u,c[j-1] if j else -1,k) for c,k in perm for j,u in enumerate(c)]
    _,sg=P.schreier_sims_incremental(base=[u for u,_,_ in seq[:18]])
    strong=[bytes(g.array_form) for g in sg if not g.is_identity]
    stages=[]
    size=1
    for u,prev,col in seq:
        if not strong:
            break
        T={u:Id}
        q=deque([u])
        tables=[tab(g) for g in strong]
        while q:
            j=q.popleft()
            for g,tg in zip(strong,tables):
                v=g[j]
                if v not in T:
                    T[v]=T[j].translate(tg)
                    q.append(v)
        stages.append((u,prev,col,T))
        size*=len(T)
        strong=[g for g in strong if g[u]==u]
    assert size==h
    return stages
def solver(x,S,y,allowed):
    ty=tab(y)
    def rec(j,t):
        tt=tab(t)
        if j==len(S):
            return x.translate(tt)==t.translate(ty)
        u,prev,col,T=S[j]
        if prev>=0:
            z=T.get(t.index(y[t[prev]]))
            return z is not None and rec(j+1,z.translate(tt))
        return any(rec(j+1,T[z].translate(tt)) for v in allowed[col] if (z:=t.index(v)) in T)
    return rec
buckets=defaultdict(list)
for _ in range(3500):
    p=bytes(P.coset_unrank(rng.randrange(h)).array_form)
    cs=cycles(p)
    sig=tuple(sorted(colors(cs)))
    if len(buckets[sig])<4:
        new=not buckets[sig]
        buckets[sig].append(p)
        if new:
            d=lcm(*map(len,cs))
            for e in range(2,d):
                if d%e==0:
                    y=power(cs,e)
                    buckets[tuple(sorted(colors(cycles(y))))].append(y)
H=[(1,h,h,1)]
known=defaultdict(list)
def consider(sig,x):
    cs=cycles(x)
    d=lcm(*map(len,cs))
    if d==1:
        return
    cols=colors(cs)
    allowed=defaultdict(list)
    for c,k in zip(cs,cols):
        allowed[k].extend(c)
    units=[a for a in range(1,d) if gcd(a,d)==1]
    ys=[power(cs,a) for a in units]
    if any(any(solver(z,S,y,allowed)(0,Id) for y in ys) for z,S in known[sig]):
        return
    S=chain(cs,cols)
    ext=solver(x,S,x,allowed)
    c=1
    for j,(u,prev,col,T) in enumerate(S):
        if prev<0:
            c*=1+sum(ext(j+1,T[v]) for v in allowed[col] if v!=u and v in T)
    aut=1+sum(solver(x,S,y,allowed)(0,Id) for y in ys[1:])
    assert h%(c*aut)==0 and len(units)%aut==0
    H.append((d,c,c*aut,len(units)//aut))
    known[sig].append((x,S))
for sig,v in buckets.items():
    consider(sig,v[0])
if sum(h//c*s for d,c,no,s in H)<h:
    for sig,v in buckets.items():
        for x in v[1:]:
            consider(sig,x)
            if sum(h//c*s for d,c,no,s in H)==h:
                break
        if sum(h//c*s for d,c,no,s in H)==h:
            break
assert sum(h//c*s for d,c,no,s in H)==h
H.sort()
print("HS:2 rational rows (order,C,Ncyc,ordinary splits):",H,flush=True)
phi=lambda d:sum(gcd(i,d)==1 for i in range(1,d+1))
B=nx.Graph()
for i,(d,c,s,f) in enumerate(R):
    no=c*phi(d)//s
    for j,(e,b,nh,z) in enumerate(H):
        if d==e and not(c%b or no%nh or (no//c)%(nh//b)):
            B.add_edge(("G",i),("H",j),weight=N//c*s)
forced=[i for i in range(len(R)) if ("G",i) not in B]
covered={i for pair in nx.max_weight_matching(B) for side,i in pair if side=="G"}
print("Co2 / HS:2 forced-missed (order,C,split,fix):",[R[i] for i in forced])
summary("Co2 / HS:2 cyclic matching",N-sum(N//c*s for i,(d,c,s,f) in enumerate(R) if i in covered))
```
