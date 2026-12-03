```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

g = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
edges = sorted(tuple(sorted(e)) for e in g.edges())
V = range(18)
F = (1 << 18) - 1
rows = tuple(sum(1 << j for j in V if i != j and set(edges[i]) & set(edges[j])) for i in V)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
idx = {e:i for i,e in enumerate(edges)}
autos = [tuple(idx[tuple(sorted((p[u],p[v])))] for u,v in edges)
         for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
swaps = [s for s in combinations(V,2) if not rows[s[0]] >> s[1] & 1]
assert len(swaps) == 117

def perm(x,ss):
    for a,b in ss:
        z = ((x>>a) ^ (x>>b)) & 1
        x = x ^ (z<<a) ^ (z<<b)
    return x

U = np.arange(F+1,dtype=np.int32)
pc = np.array([i.bit_count() for i in range(F+1)],dtype=np.int8)
un = np.zeros_like(U)
once = np.zeros_like(U)
for u,r in enumerate(rows):
    a = 1<<u
    un[a:2*a] = un[:a] | r
    once[a:2*a] = (once[:a] & ~r) | (r & ~un[:a])
T0 = U[pc==9]
tf = [((T0>>i)&1).astype(np.int8) for i in V]
nt = [pc[T0&r] for r in rows]
q0 = sum(x*(1-t) for x,t in zip(nt,tf))

def matching(masks, need):
    mates = {}
    def aug(i,seen):
        for v in bits(masks[i]):
            if v in seen:
                continue
            seen.add(v)
            if v not in mates or aug(mates[v],seen):
                mates[v]=i
                return True
        return False
    for i in sorted(range(len(masks)),key=lambda i:masks[i].bit_count()):
        if aug(i,set()) and len(mates)==need:
            return True
    return False

for k in (1,2):
    todo = ({(s,) for s in swaps} if k==1 else
            {(s,t) for s,t in combinations(swaps,2) if len(set(s+t))==4})
    S = Counter()
    examples = []
    # Swapping k pairs can decrease the external neighbourhood by at most k.
    sel = (pc>=2)&(pc<=13)&(pc[un & ~U]<=4+k)
    us,bs,os = U[sel],un[sel],once[sel]
    while todo:
        ss = min(todo)
        orb = {tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in ss)) for p in autos}
        assert orb <= todo
        todo -= orb
        w = len(orb)
        S["bases"]+=w
        q = q0.copy()
        for a,b in ss:
            q += (nt[a]-nt[b])*(tf[a]-tf[b])
        ts = T0[q<=8]
        S["q<=8_masks"] += w*len(ts)
        if not len(ts): continue
        C = tuple(perm(r,ss) for r in rows)
        boundary = perm(bs,ss) & ~us
        ix = np.flatnonzero(pc[boundary]<=4)
        shores,bd = us[ix],boundary[ix]
        unique = perm(os[ix],ss) & bd
        plausible = [0]*18
        for v in V:
            poss = shores[((unique>>v)&1)!=0]
            if len(poss):
                tails = int(np.bitwise_or.reduce(poss))
                for u in bits(tails):
                    if C[u]>>v&1: plausible[u] |= 1<<v
        for u in V:
            bad = C[u] & ~plausible[u]
            if bad:
                ts=ts[((ts>>u&1)==0)|((ts&bad)==bad)]
        S["base_heavy_shore_masks"]+=w*len(ts)
        if not len(ts): continue
        # A missing heavy arc also requires a nonsingleton tail and head shore.
        small = (pc[bd]<=3) & (pc[F ^ (bd|shores)]>=2)
        left,right = shores[small],F ^ (bd[small]|shores[small])
        E = [int(np.bitwise_or.reduce(right[((left>>u)&1)!=0],initial=0)) for u in V]
        num = 0
        for T in map(int,ts):
            H = F^T
            if not matching([C[v]&T for v in bits(H)],4): continue
            S["reverse_matching_masks"]+=w
            if not matching([E[u]&H for u in bits(T)],9): continue
            num+=1
            if len(examples)<6: examples.append((ss,T))
        if num:
            S["final_orbits"]+=1
            S["final_bases"]+=w
            S["final_masks"]+=w*num
            S["unweighted_final_masks"]+=num
    print(k,dict(S),"examples",examples,flush=True)
```
