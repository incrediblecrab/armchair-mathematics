```python
import itertools as it
import random
from collections import Counter
import networkx as nx
import numpy as np

rng = random.Random(261030719)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ei[tuple(sorted((u,v)))]
F = [t for t in it.combinations(range(12),3) if all(G.has_edge(u,v) for u,v in it.combinations(t,2))]
fi = {t:i for i,t in enumerate(F)}
FM = [sum(1 << edge(u,v) for u,v in it.combinations(t,2)) for t in F]
a,b,c = F[0]
fixed = (edge(a,b),edge(a,c),edge(b,c))
auts = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
ep = np.array([[edge(p[u],p[v]) for u,v in E] for p in auts])
rot = [[fi[tuple(sorted(p[v] for v in t))] for t in F] for p in auts
       if any(p[v]!=v for v in G) and all(p[p[p[v]]]==v for v in G)]
def invariant(S):
    return any(all(p[j] in S for j in S) for p in rot)
allowed = {sum(1<<j for j in s) for s in it.combinations(range(1,20),6)
           if not invariant(set(s))}
print("face, fixed edge indices, automorphisms, order-three elements, eligible marked face sets:",
      F[0], fixed, len(auts), len(rot), len(allowed), flush=True)

# Any forbidden odd cycle has at most seven core edges. Include every such simple cycle.
cycles = {i:[] for i in range(3,8)}
def walk(path):
    u = path[-1]
    if len(path)>=3 and path[1]<u and G.has_edge(u,path[0]):
        cycles[len(path)].append([edge(x,y) for x,y in zip(path,path[1:]+path[:1])])
    if len(path)<7:
        for v in G[u]:
            if v>path[0] and v not in path:
                walk(path+[v])
for u in range(12):
    walk([u])
C = {k:np.asarray(v,dtype=np.int16) for k,v in cycles.items()}
print("core cycles by size:", {k:len(v) for k,v in C.items()}, flush=True)

triples = [x for x in range(128) if x.bit_count()==3]
ALL = (1<<35)-1
def ok(x,y,L):
    h = (x&y).bit_count()
    return h<=L//2 if L%2 else 3-h<=L//2
sup = {L:[sum(1<<j for j,y in enumerate(triples) if ok(x,y,L)) for x in triples]
       for L in range(1,11)}
def color(ls):
    adj = [[] for _ in G]
    for (u,v),L in zip(E,ls):
        if L<6:
            adj[u].append((v,L)); adj[v].append((u,L))
    d = [ALL]*12
    d[a] = 1<<triples.index(7)
    d[b] = 1<<triples.index(56)
    def search(d,queue):
        while queue:
            u = queue.pop()
            for v,L in adj[u]:
                av = d[u]; reach = 0
                while av and reach&d[v]!=d[v]:
                    bit = av&-av; av -= bit
                    reach |= sup[L][bit.bit_length()-1]
                new = d[v]&reach
                if not new:
                    return
                if new!=d[v]:
                    d[v] = new; queue.append(v)
        vs = [v for v in G if d[v]&(d[v]-1)]
        if not vs:
            return [triples[x.bit_length()-1] for x in d]
        v = min(vs,key=lambda v:(d[v].bit_count(),-len(adj[v]),v))
        opts = d[v]
        while opts:
            bit = opts&-opts; opts -= bit
            dd = d.copy(); dd[v] = bit
            sol = search(dd,[v])
            if sol is not None:
                return sol
    return search(d,[a,b])

states = np.arange(4096,dtype=np.int32)
pop = np.array([int(x).bit_count() for x in states])
ends = np.array([((states>>u)&1)+((states>>v)&1) for u,v in E],dtype=np.int16)
def alpha(ls):
    score = pop.copy()
    for L,uv in zip(ls,ends):
        if L==1:
            score -= 1000*(uv==2)
        else:
            score += np.maximum(0,(L-uv)//2)
    return int(score.max())

seen = set()
nonfacial = 0
hist = Counter()
best = None
while len(seen)<1536:
    P = rng.getrandbits(30)
    for i,odd in zip(fixed,(1,1,0)):
        P = (P & ~(1<<i)) | (odd<<i)
    S = sum(((P&m).bit_count()%2)<<j for j,m in enumerate(FM))
    if S not in allowed:
        continue
    base = np.array([2-((P>>i)&1) for i in range(30)],dtype=np.int16)
    rows,need,facial = [],[],[]
    for k,cc in C.items():
        lengths = base[cc].sum(axis=1)
        for row,d in zip(cc[(lengths<9)&(lengths%2==1)], lengths[(lengths<9)&(lengths%2==1)]):
            rows.append(row); need.append((9-int(d))//2); facial.append(k==3)
    M = np.zeros((len(rows),30),dtype=np.int16)
    for j,row in enumerate(rows):
        M[j,row] = 1
    need = np.array(need,dtype=np.int16)
    x = np.zeros(30,dtype=np.int16)
    rem = need.copy()
    # Randomized covering followed by reverse deletion; every retained increment must be essential.
    while np.any(rem>0):
        j = rng.choice(np.flatnonzero(rem>0))
        opts = [int(i) for i in rows[j] if i not in fixed]
        i = rng.choice(opts)
        x[i] += 1
        rem -= M[:,i]
    order = list(range(30)); rng.shuffle(order)
    for i in order:
        if x[i]:
            drop = min(int(x[i]),int((-rem[M[:,i]!=0]).min()))
            x[i] -= drop; rem += drop*M[:,i]
    assert np.all(rem<=0) and all(np.any((rem==0)&(M[:,i]!=0)) for i in np.flatnonzero(x))
    ls = base+2*x
    assert tuple(ls[list(fixed)])==(1,1,2) and max(ls)<=10
    key = min(bytes(row) for row in ls[ep].astype(np.uint8))
    if key in seen:
        continue
    seen.add(key)
    nonfacial += any(not np.any((rem==0)&np.array(facial)&(M[:,i]!=0)) for i in np.flatnonzero(x))
    ls = list(map(int,ls))
    sol = color(ls)
    if sol is None:
        print("INTEGRAL COLORING FAILED; needs rational LP. edges, lengths:",E,ls,flush=True)
        break
    assert all(v.bit_count()==3 for v in sol) and all(ok(sol[u],sol[v],L) for (u,v),L in zip(E,ls))
    W = 12+sum(i-1 for i in ls)
    A = alpha(ls)
    margin = 3*W-7*A
    hist[margin] += 1
    if best is None or margin>best[0] or (margin==best[0] and W>best[1]):
        best = (margin,W,A,ls,sol,sorted(i for i in range(20) if S>>i&1))
print("distinct minimal orbits, integral branch-mass certificates, needed a nonfacial tight cycle:",
      len(seen), sum(hist.values()), nonfacial)
print("uniform margins:", sorted(hist.items()))
print("best (margin,W,A,lengths,branch color bitmasks,odd face indices):",best)
print("edge order:",E)
```
