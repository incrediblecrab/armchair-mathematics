```python
import itertools as I
import time, math, random
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

# All data are rebuilt in this run; no dependence on sandbox persistence.
t0 = time.monotonic()
Q = list(I.permutations(range(5)))
def canon(s):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in s)
def compositions(k,n):
    if n == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for r in compositions(k-i,n-1):
                yield (i,)+r
def census():
    yield 5, tuple((i,(i+1)%5) for i in range(5)), tuple(range(5))
    for g in nx.graph_atlas_g():
        n = len(g)
        if n not in (2,4,6) or not nx.is_connected(g) or max(dict(g.degree()).values())>3:
            continue
        uv = sorted(tuple(sorted(e)) for e in g.edges())
        autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        def image(core,a):
            return tuple(sorted((min(a[u],a[v]),max(a[u],a[v]),*h) for u,v,*h in core))
        seen = set()
        for hs in I.product(*(range(1,5-max(g.degree(u),g.degree(v))) for u,v in uv)):
            es = [e for e,h in zip(uv,hs) for _ in range(h)]
            rem = [3]*n
            for u,v in es:
                rem[u]-=1
                rem[v]-=1
            if any(d not in (0,2) for d in rem):
                continue
            core = tuple(sorted(es+[(u,u) for u,d in enumerate(rem) if d]))
            if core in seen: continue
            images = [image(core,a) for a in autos]
            seen.update(images)
            stab = [a for a,h in zip(autos,images) if h==core]
            done = set()
            for h in compositions(5,len(core)):
                if any(u==v and l<2 for (u,v),l in zip(core,h)): continue
                if any(core[j]==core[j-1] and (h[j]<h[j-1] or h[j]==0) for j in range(1,len(h))): continue
                dec = tuple((*e,l) for e,l in zip(core,h))
                if dec in done: continue
                done.update(image(dec,a) for a in stab)
                es = []
                z = n
                for u,v,l in dec:
                    path = [u,*range(z,z+l),v]
                    es.extend(zip(path,path[1:]))
                    z+=l
                yield z,tuple(es),tuple(range(n,z))
def plan(n,es,ps):
    nb=[[] for _ in range(n)]
    for u,v in es:
        nb[u].append(v); nb[v].append(u)
    ins=set(ps); seq=[]
    while len(ins)<n:
        u=max(set(range(n))-ins,key=lambda u:(sum(w in ins for w in nb[u]),
              sum(set(nb[w])<=ins|{u} for w in nb[u]),-u))
        seq.append(u);ins.add(u)
    rank={u:0 for u in ps};rank.update((u,j) for j,u in enumerate(seq,1))
    steps=[([],[],[]) for _ in range(len(seq)+1)]
    for u,v in es:steps[max(rank[u],rank[v])][0].append((u,v))
    for u in range(n):
        st=steps[max(rank[v] for v in nb[u])]
        if u in ps:st[2].append((ps.index(u),*nb[u]))
        else:st[1].append(tuple(nb[u]))
    return n,ps,seq,steps
def spec(k,es):
    masks=[]
    for j in range(5):
        a=[sum(1<<i for i,e in enumerate(es) if e[j]==x) for x in range(k)]
        masks.append([sum(a[x] for x in range(k) if m>>x&1) for m in range(1<<k)])
    return (1<<len(es))-1,masks
def evaluate(pl,k,p,sp):
    n,ps,seq,steps=pl; full,masks=sp
    c=[-1]*n
    for u,x in zip(ps,p):c[u]=x
    found=0
    def visit(t,b):
        nonlocal found
        ed,tri,ends=steps[t]
        for u,v in ed:
            if c[u]==c[v]:return
        for u,v,w in tri:
            a,d,f=c[u],c[v],c[w]
            if a==d==f or (a!=d and a!=f and d!=f):return
        for j,u,v in ends:
            a,d=c[u],c[v]
            m=(1<<a)|(1<<d) if a!=d else ((1<<k)-1)&~((1<<p[j])|(1<<a))
            b &= masks[j][m]
        if not b&~found:return
        if t==len(seq):found|=b;return
        u=seq[t]
        for x in range(k):
            c[u]=x;visit(t+1,b)
            if not b&~found:break
    visit(0,full)
    return found
groups=defaultdict(list)
for p in I.product(range(4),repeat=5):
    if canon(p)==p:
        for e in I.product(*[[x for x in range(4) if x!=y] for y in p]):
            if canon(p+e)==p+e:groups[p].append(e)
rows=[p+e for p,es in groups.items() for e in es]
L=len(rows); assert L==10376
fs=[(p,len(es),spec(4,es)) for p,es in groups.items()]
mm=spec(6,[(1,2,3,4,5)])
# Relative inside colours at finite sites: (0,1,3,2,4).
# The outside colours (1,0,4,1,0) index these inside colours at (1,0,4,1,0).
ext=[]
for q in Q:
    e=[0]*5
    for j,h in enumerate((1,0,4,1,0)):e[q[j]]=q[h]
    ext.append(e)
mx=spec(5,ext)
records=[]
cnt=Counter()
for n,es,ps in census():
    cnt[n]+=1; pl=plan(n,es,ps)
    mono=evaluate(pl,6,(0,)*5,mm)
    mixed=evaluate(pl,5,tuple(range(5)),mx)
    if not mono and not mixed:continue
    b=o=0
    for p,l,sp in fs:
        b |= evaluate(pl,4,p,sp)<<o; o+=l
    assert b and o==L
    records.append((n,es,ps,mono,mixed,b))
assert dict(cnt)=={5:1,7:6,9:52,11:536}
def big(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def small(b):
    return np.unpackbits(np.frombuffer(b.to_bytes((L+7)//8,"little"),dtype=np.uint8),bitorder="little")[:L]
R=np.array(rows,dtype=np.int32); p4=4**np.arange(10,dtype=np.int32)
p12=12**np.arange(5,dtype=np.int32); N=12**5
LOOK=np.full(4**10,-1,dtype=np.int32); orbit=np.full(N,-1,dtype=np.int32)
def codes(a):
    p,e=a[:,:5],a[:,5:]
    return (3*p+e-(e>p))@p12
for perm in I.permutations(range(4)):
    a=np.array(perm,dtype=np.int32)[R]
    LOOK[a@p4]=np.arange(L); orbit[codes(a)]=np.arange(L)
assert np.all(orbit>=0)
take=[]
for q in Q:
    inv=list(np.argsort(q)); take.append(LOOK[R[:,inv+[5+j for j in inv]]@p4])
take=np.array(take)
pools=[{},{}]
for h,(n,es,ps,mono,mixed,b) in enumerate(records):
    a=np.packbits(small(b)[take],axis=1,bitorder="little")
    for j in range(120):
        if mono or mixed>>j&1:
            t=int.from_bytes(a[j].tobytes(),"little")
            if mono:pools[0].setdefault(t,(h,j))
            if mixed>>j&1:pools[1].setdefault(t,(h,j))
def minimize(pool):
    arr=sorted(pool,key=int.bit_count); A=np.stack([small(b) for b in arr])
    freq=A.sum(axis=0); inv=[big(col) for col in A.T]
    alive=(1<<len(arr))-1
    out=[]
    while alive:
        v=alive&-alive;i=v.bit_length()-1; alive^=v
        b=arr[i];out.append(b); ix=np.flatnonzero(A[i])
        maybe=alive
        for r in ix[np.argsort(freq[ix],kind="stable")[:80]]:
            maybe &= inv[r]
            if not maybe:break
        while maybe:
            v=maybe&-maybe;j=v.bit_length()-1
            if b&arr[j]==b:alive^=v
            maybe^=v
    return out
FULL=(1<<L)-1
def intersect(ts):
    b=FULL
    for t in ts:
        b &= t
    return b
mins=[minimize(p) for p in pools]
for i in range(2):
    ms=mins[i]; p=pools[i]
    print(("mono","mixed")[i],"distinct/minimal/common",len(p),len(ms),intersect(ms).bit_count(),
          "minima by representative order",dict(Counter(records[p[t][0]][0] for t in ms)),flush=True)
pent=records[0][5]; assert records[0][0]==5
ix=np.arange(N); canonmask=big(np.isin(ix,codes(R)))
masks=[[big(ix//12**j%12==k) for k in range(12)] for j in range(5)]
rev=[3*e+p-int(p>e) for p in range(4) for e in range(4) if p!=e]
@lru_cache(maxsize=512)
def expand(t):return big(small(t)[orbit])
adj0=[[j for j in range(6) if j!=i] for i in range(6)]
adj1=[[5]+[(i+d)%5 for d in range(1,5)] for i in range(5)]+[list(range(5))]
class Limit(Exception):pass
def solve(ts,mixed,lim=1500):
    adj=(adj0,adj1)[mixed]; out=[-1]*6; nodes=0
    dom=[expand(t) for t in ts]
    def dfs(ds,left,root):
        nonlocal nodes
        if not left:return True
        i=min(left,key=lambda j:ds[j].bit_count())
        x=ds[i] & canonmask if root else ds[i]
        rem=[j for j in left if j!=i]
        while x:
            nodes+=1
            if nodes>lim:raise Limit
            v=x&-x;x^=v;code=v.bit_length()-1;out[i]=code
            new=ds[:]
            for j in rem:
                k=code//12**adj[i].index(j)%12
                new[j] &= masks[adj[j].index(i)][rev[k]]
                if not new[j]:break
            else:
                if dfs(new,rem,False):return True
        return False
    try: yes=dfs(dom,list(range(6)),True)
    except Limit:return "limit",nodes
    if not yes:return None,nodes
    for i,code in enumerate(out):
        assert ts[i]>>int(orbit[code])&1
        for d,j in enumerate(adj[i]):
            assert rev[code//12**d%12]==out[j]//12**adj[j].index(i)%12
    return tuple(out),nodes

for i in range(2):
    ts=[intersect(mins[i])]*(6-i)+[pent]*i
    print("universal",i,solve(ts,i,15000),flush=True)

# Split the role pool by cap order as a second exact, simultaneous cover.
# Groups are over physical caps, not just minimum representatives. For the
# mixed role, this lets us require at least one actual nonpentagon cap.
for mode,pool in enumerate(pools):
    sizegroups=defaultdict(dict)
    for h,(n,es,ps,m,k,b) in enumerate(records):
        if not (k if mode else m):continue
        a=np.packbits(small(b)[take],axis=1,bitorder="little")
        for j in range(120):
            if mode and not k>>j&1:continue
            t=int.from_bytes(a[j].tobytes(),"little")
            sizegroups[n][t]=sizegroups[n].get(t,0)+1
    core={n:intersect(g) for n,g in sizegroups.items()}
    mult={n:sum(g.values()) for n,g in sizegroups.items()}
    print("order/ordered physical caps/common rows",mode,[(n,mult[n],v.bit_count()) for n,v in core.items()],flush=True)
    stats=Counter(); covered=0; total=0; hardest=(0,None)
    # Finite mixed roles are covariant under cyclic shifts. Use one check
    # per necklace, but count all ordered assignments.
    for ns in I.product(core,repeat=6-mode):
        if mode and max(ns)==5:continue
        if mode:
            rotations={ns[j:]+ns[:j] for j in range(5)}
            if ns!=min(rotations):continue
            w=len(rotations)
        else:w=1
        weight=w*math.prod(mult[n] for n in ns);total+=weight
        ts=[core[n] for n in ns]+[pent]*mode
        ans,nd=solve(ts,mode,500) if all(ts) else (None,0)
        if isinstance(ans,tuple):
            covered+=weight;stats["covered order profiles"]+=w
            if nd>hardest[0]:hardest=(nd,ns)
        else:stats["limit" if ans=="limit" else "no common solution"]+=w
    print("common-row cover",mode,stats,"ordered planted assemblies covered",covered,"of",total,
          "hardest covered",hardest,flush=True)
# Test individual six-tuples biased toward the smallest retained tables.
# Record attempted branch limits separately; a limit is never UNSAT.
rng=random.Random(310947)
for mode,ms in enumerate(mins):
    limits=Counter(); hardest=(0,None); examples=[]
    for trial in range(240):
        if time.monotonic()-t0>245:break
        if trial<40:
            t=ms[trial%len(ms)]; ts=[t]*(6-mode)
        else:
            ts=[ms[int(len(ms)*rng.random()**3)] for _ in range(6-mode)]
        if mode and all(records[pools[mode][t][0]][0]==5 for t in ts):continue
        chosen=[pools[mode][t] for t in ts]
        ans,nd=solve(ts+[pent]*mode,mode,3000)
        label="SAT" if isinstance(ans,tuple) else ("limit" if ans=="limit" else "table-UNSAT")
        limits[label]+=1
        if nd>hardest[0]:hardest=(nd,chosen)
        if label=="table-UNSAT":
            print("RECHECK tuple",mode,[(records[h][:3],Q[j]) for h,j in chosen],flush=True);break
        if label=="SAT" and not examples:examples=[chosen,ans]
    print("individual",mode,dict(limits),"max trials",hardest,"example",examples,flush=True)
print("elapsed",round(time.monotonic()-t0,2))
```
