```python
from collections import Counter, defaultdict
from functools import lru_cache
import os, pickle, tempfile
import numpy as np

def rotation(F):
    r = {}
    for f in F:
        for i, v in enumerate(f):
            r[v, f[i-1]] = f[(i+1) % len(f)]
    return r

def mapkey(F):
    r = rotation(F)
    rev = {(v,w):u for (v,u),w in r.items()}
    nb = defaultdict(list)
    for v,u in r:
        nb[v].append(u)
    sig = {v:(len(ns), tuple(sorted(len(nb[u]) for u in ns))) for v,ns in nb.items()}
    groups = defaultdict(list)
    for v,u in r:
        groups[sig[v],sig[u]].append((v,u))
    roots = groups[min(groups, key=lambda x:(len(groups[x]),x))]
    best = None
    for v,u in roots:
        for rot in (r,rev):
            ids = {v:0}
            order = [(v,u)]
            code = bytearray()
            for a,start in order:
                b = start
                code.append(len(nb[a]))
                while True:
                    if b not in ids:
                        ids[b] = len(ids)
                        order.append((b,a))
                    code.append(ids[b])
                    b = rot[a,b]
                    if b == start:
                        break
            c = bytes(code)
            if best is None or c < best:
                best = c
    return best

def children(F,M):
    deg = Counter(v for f in F for v in f)
    z = max(deg)+1
    ins = tuple(range(z+1,z+M))
    for j,f in enumerate(F):
        for i,y in enumerate(f):
            if deg[y] != 2:
                continue
            u,v = f[i-1],f[(i+1)%len(f)]
            ff = f[:i]+(z,)+f[i+1:]
            yield (u,y,v), F[:j]+(ff,)+F[j+1:]+((u,y)+ins+(z,), (y,v,z)+ins[::-1])

def openings(F,L):
    face = {(x,f[(i+1)%len(f)]):(j,i)
            for j,f in enumerate(F) for i,x in enumerate(f)}
    for (u,v),(j,i) in face.items():
        if u >= v:
            continue
        h,t = face[v,u]
        f,g = F[j],F[h]
        if h == j or len(f)!=L or len(g)!=L or len(set(f)&set(g))!=2:
            continue
        a,b = f[i:]+f[:i],g[t:]+g[:t]
        rim = (v,)+a[2:]+(u,)+b[2:]
        assert len(set(rim))==2*L-2
        yield (u,v),rim,tuple(f for n,f in enumerate(F) if n not in (j,h))+(rim,)

k=2
n=12
masks = [s for s in range(1<<n) if not (s & ((s<<1)|(s>>(n-1))))]
assert len(masks)==322
index = {s:i for i,s in enumerate(masks)}
perms = np.array([[index[sum(1<<((h+e*i)%n) for i in range(n) if (s>>i)&1)]
                   for s in masks] for e in (1,-1) for h in range(n)])
card = np.array([s.bit_count() for s in masks],dtype=np.int16)

def trace_table(E,N):
    adj = [0]*N
    for a,b in E:
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    @lru_cache(None)
    def alpha(p):
        if not p:
            return 0
        b = p & -p
        q = p ^ b
        nei = adj[b.bit_length()-1] & q
        if not nei:
            return 1+alpha(q)
        return max(alpha(q),1+alpha(q & ~nei))
    ans=[]
    interior=(1<<N)-(1<<n)
    for s in masks:
        blocked=0
        t=s
        while t:
            b=t & -t
            blocked |= adj[b.bit_length()-1]
            t ^= b
        ans.append(-1000 if blocked&s else s.bit_count()+alpha(interior & ~blocked))
    return np.array(ans,dtype=np.int16)

base=tuple(range(7))
parents=[((),(base,base[::-1]))]
data=[]
profiles={}
for d in range(2,6):
    seen=set()
    nxt=[]
    for hist,F in parents:
        for step,G in children(F,5):
            key=mapkey(G)
            if key not in seen:
                seen.add(key)
                nxt.append((hist+(step,),G))
    parents=nxt
    seen=set()
    raw=0
    start=len(data)
    for hist,F in parents:
        for e,rim,D in openings(F,7):
            raw+=1
            key=mapkey(D)
            if key in seen:
                continue
            seen.add(key)
            N=5*d+2
            labels=rim+tuple(sorted(set(range(N))-set(rim)))
            ren={v:i for i,v in enumerate(labels)}
            E=tuple(sorted((ren[u],ren[v]) for u,v in rotation(D) if ren[u]<ren[v]))
            f=trace_table(E,N)
            assert max(f) in (2*d+1,2*d+2)
            norm=np.where(f<0,-1000,f-2*d).astype(np.int16)
            pkey=min(row.tobytes() for row in norm[perms])
            if pkey not in profiles:
                profiles[pkey]=len(data)
            data.append((d,hist,e,labels,E,f))
    print("depth,closed_maps,raw_openings,distinct_disks,cumulative_normalized_table_orbits:",
          d,len(parents),raw,len(data)-start,len(profiles),flush=True)

with tempfile.NamedTemporaryFile(prefix="sharp_c12_",suffix=".pkl",delete=False) as out:
    pickle.dump((masks,perms,card,data),out,protocol=5)
    print("generated disk tables:",out.name,flush=True)

# Screen all normalized table pairs before spending time on eligibility or colorings.
P=np.array([np.frombuffer(key,dtype=np.int16) for key in profiles])
if len(P)<=1500:
    hist=Counter()
    for i,p in enumerate(P):
        for q in P[i:]:
            scores=(p+q[perms]-card).max(axis=1)
            hist.update(map(int,scores))
    print("A-2(d1+d2), before odd-girth filter, unordered normalized table pairs x 24:",sorted(hist.items()))
    print("strict unit certificate would require offset <= -4")
```
