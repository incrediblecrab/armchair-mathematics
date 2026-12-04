```python
from collections import Counter, deque
from functools import lru_cache
import networkx as nx
import numpy as np

def masks_passing(G, E):
    n, m = len(G), len(E)
    _, emb = nx.check_planarity(G)
    faces = {}
    nf = 0
    for u,v in E:
        for i,j in ((u,v),(v,u)):
            if (i,j) not in faces:
                f = emb.traverse_face(i,j)
                for s,t in zip(f,f[1:]+f[:1]):
                    faces[s,t] = nf
                nf += 1
    mask = (1 << (nf-1))-1
    gen = [((1<<faces[u,v]) ^ (1<<faces[v,u])) & mask for u,v in E]
    dist = [-1]*(mask+1)
    dist[0] = 0
    q = deque([0])
    while q:
        s = q.popleft()
        for g in gen:
            t = s ^ g
            if dist[t] < 0:
                dist[t] = dist[s]+1
                q.append(t)
    B = np.arange(1<<m,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<m)),np.int16)
    syn = np.zeros(1<<m,dtype=np.int32)
    for i,g in enumerate(gen):
        syn[1<<i:2<<i] = syn[:1<<i] ^ g
    tau = np.array(dist,dtype=np.int16)[syn[::-1]]
    a = np.zeros(1<<m,dtype=np.int16)
    for S in range(1<<n):
        eq = both = 0
        for i,(u,v) in enumerate(E):
            if ((S>>u) ^ (S>>v)) & 1 == 0:
                eq |= 1<<i
                if S & (1<<u):
                    both |= 1<<i
        np.maximum(a,S.bit_count()-both.bit_count()+pc[B & eq],out=a)
    d = n+pc-2*a
    return [(int(b),int(a[b]),int(d[b])) for b in B[
        (d >= 2) & (7*(tau-d) <= m-n-2*d-2)]]

def alpha(F):
    V = sorted(F)
    pos = {v:i for i,v in enumerate(V)}
    nbr = [sum(1<<pos[u] for u in F[v]) for v in V]
    @lru_cache(None)
    def rec(S):
        if not S:
            return 0
        bit = S & -S
        R = S ^ bit
        return max(rec(R),1+rec(R & ~nbr[bit.bit_length()-1]))
    return rec((1<<len(V))-1)

def min_tjoin(C):
    if not C.number_of_edges():
        return 0
    _, emb = nx.check_planarity(C)
    seen = set()
    face = {}
    T = 0
    nf = 0
    for u in C:
        for v in C[u]:
            if (u,v) not in seen:
                f = emb.traverse_face(u,v,seen)
                for s,t in zip(f,f[1:]+f[:1]):
                    face[s,t] = nf
                if len(f)%2:
                    T |= 1<<nf
                nf += 1
    gen = {((1<<face[u,v]) ^ (1<<face[v,u])) for u,v in C.edges()}
    q = deque([(0,0)])
    seen = {0}
    while q:
        s,b = q.popleft()
        if s == T:
            return b
        for g in gen:
            t = s ^ g
            if t not in seen:
                seen.add(t)
                q.append((t,b+1))
    raise AssertionError("unreachable face parity")

def typ(C):
    n = len(C)
    if n <= 2:
        return "K"+str(n)
    branches = [v for v in C if C.degree(v) != 2]
    if not branches:
        return "odd cycle" if n%2 else "even cycle"
    paths = []
    for u in branches:
        for v in C[u]:
            prev,cur,L = u,v,1
            while C.degree(cur)==2:
                nxt, = set(C[cur])-{prev}
                prev,cur = cur,nxt
                L += 1
            if u < cur:
                paths.append((u,cur,L))
    if (len(branches)==4 and len(set((u,v) for u,v,L in paths))==6
            and all(L%2 for u,v,L in paths)):
        return "odd K4 subdivision"
    return ("other",n,C.number_of_edges(),tuple(sorted(dict(C.degree()).values())))

profiles = Counter()
margins = Counter()
unresolved = []
witness = {}
for idx,G in enumerate(nx.graph_atlas_g()):
    if len(G)<4 or min(dict(G.degree()).values())<3:
        continue
    if not nx.is_biconnected(G) or not nx.check_planarity(G)[0]:
        continue
    E = sorted(tuple(sorted(e)) for e in G.edges())
    for B,a,d in masks_passing(G,E):
        F = nx.Graph()
        F.add_nodes_from(G)
        for i,(u,v) in enumerate(E):
            if B & (1<<i):
                F.add_edges_from([(u,len(G)+i),(len(G)+i,v)])
            else:
                F.add_edge(u,v)
        assert alpha(F)==a and len(F)-2*a==d
        for u,v in sorted(tuple(sorted(e)) for e in F.edges()):
            F.remove_edge(u,v)
            if alpha(F)>a:
                F.add_edge(u,v)
        # F is spanning and has the same alpha as the base graph. Keep only
        # F's paths: the deficit stays d and the extension cost only drops.
        margin = 0
        types = []
        for vs in nx.connected_components(F):
            C = F.subgraph(vs)
            ac = alpha(C)
            dc = len(C)-2*ac
            tau = min_tjoin(C)
            assert tau>=dc
            # For surviving paths, 2 X_C >= (2k+3)tau - |E(C)|.
            # Thus A_C - k*d_C is bounded below for every k>=2 by:
            margin += ac - 2*dc + (7*tau-C.number_of_edges()+1)//2
            types.append(str(typ(C)))
        key = tuple(sorted(Counter(types).items()))
        profiles[key] += 1
        margins[margin] += 1
        witness.setdefault(margin,(idx,B,sorted(tuple(sorted(e)) for e in F.edges())))
        if margin<0:
            unresolved.append((idx,B))
print("Reduced spanning critical types:",profiles)
print("All-k lower bounds on A-kd, by number of original survivors:",sorted(margins.items()))
print("Unresolved:",len(unresolved),unresolved[:12])
print("Smallest bound witness (atlas index, base length-2 mask, retained edges):",witness[min(witness)])
```
