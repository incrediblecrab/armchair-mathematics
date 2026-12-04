```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
axes = (1, 2, 4)
edges = sorted((u, u ^ h) for u in range(8) for h in axes if u < (u ^ h))
ei = {e:i for i,e in enumerate(edges)}
def edge(u,v):
    return ei[min(u,v), max(u,v)]
faces = []
for h in axes:
    p,q = (i for i in axes if i != h)
    for z in (0,h):
        faces.append((z,z^p,z^p^q,z^q))

ids = np.arange(3**12, dtype=np.int32).reshape((3,)*12)
keep = np.ones(ids.shape, dtype=bool)
for perm in it.permutations(axes):
    for flip in range(8):
        g = [flip ^ sum(perm[i] for i in range(3) if v & (1<<i)) for v in range(8)]
        keep &= ids <= ids.transpose([edge(g[u],g[v]) for u,v in edges])
L = 1 + np.column_stack(np.unravel_index(ids[keep],ids.shape))
F = np.column_stack([L[:,[edge(f[i-1],f[i]) for i in range(4)]].sum(1) for f in faces])
L = L[(F != 5).all(1) & (F%2 != 0).any(1)]
assert len(L) == 8670
# A bipartite base needs no search: its two disjoint pairs leave color 5
# unused on EVERY triple. Work through nonbipartite orbits in a fixed shuffle.
order = np.random.default_rng(20261204).permutation(len(L))

def instance(lens):
    n = 8
    paths, E = {}, []
    for (u,v),k in zip(edges,lens):
        path = [u,*range(n,n+k-1),v]
        n += k-1
        paths[u,v],paths[v,u] = path,path[::-1]
        E.extend(zip(path,path[1:]))
    adj = [set() for _ in range(n)]
    for u,v in E:
        adj[u].add(v); adj[v].add(u)
    short = [s | {a for c in s for d in adj[c] for a in adj[d]} for s in adj]
    triples = []
    for f in faces:
        rim = sum((paths[f[i-1],f[i]][:-1] for i in range(4)),[])
        opts = set()
        for i,b in enumerate(rim):
            c,d = rim[i-1],rim[(i+1)%len(rim)]
            for a in rim:
                if a in (b,c,d) or a in adj[c] or a in adj[d] or a in short[b]:
                    continue
                opts.add(tuple(sorted((a,c,d))))
        triples.append(sorted(opts))
    return n,E,triples

def cover(lens, node_limit=95):
    n,E,facespec = instance(lens)
    clauses = []
    def v(i,j): return 5*i+j+1
    for i in range(n):
        pos = [v(i,j) for j in range(5)]
        clauses.extend([pos[:j]+pos[j+1:] for j in range(5)])
        clauses.extend([[-p,-q,-r] for p,q,r in it.combinations(pos,3)])
    for i,k in E:
        clauses.extend([[-v(i,j),-v(k,j)] for j in range(5)])
    u,w = E[0]
    clauses.extend([[v(u,0)],[v(u,1)],[v(w,2)],[v(w,3)]])
    nv = 5*n
    activation, spec, groups = {}, {}, []
    for opts in facespec:
        group = []
        for t in opts:
            if t not in activation:
                aux = list(range(nv+1,nv+6))
                nv += 6
                activation[t],spec[nv] = nv,t
                clauses.append([-nv,*aux])
                for j,y in enumerate(aux):
                    for i in t:
                        clauses.append([-y,-v(i,j)])
            group.append(activation[t])
        groups.append(tuple(group))
    nodes = leaves = 0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        todo = [groups]
        while todo:
            if nodes >= node_limit:
                return "node cap",nodes,leaves,None
            K = todo.pop()
            acts = sorted(set(it.chain.from_iterable(K)))
            nodes += 1
            s.conf_budget(5000)
            ok = s.solve_limited(assumptions=acts)
            if ok is None:
                return "conflict cap",nodes,leaves,None
            if ok:
                model = set(p for p in s.get_model() if p>0)
                mask = [sum(1<<j for j in range(5) if v(i,j) in model) for i in range(n)]
                assert all(x.bit_count()==2 for x in mask)
                assert all(not(mask[i]&mask[k]) for i,k in E)
                assert all((mask[a]|mask[c]|mask[d]) != 31 for a,c,d in map(spec.get,acts))
                leaves += 1
                continue
            core = set(s.get_core() or [])
            assert core
            # A node represents every choice of at most one patch per face.
            # Splitting one face's options into two parts covers that whole node.
            split = [i for i,g in enumerate(K) if len(core.intersection(g))>=2]
            if not split:
                return "legal integral obstruction",nodes,leaves,[(i,spec[p]) for i,g in enumerate(K) for p in g if p in core]
            i = min(split,key=lambda i:(len(K[i])/len(core.intersection(K[i])),len(K[i])))
            g = K[i]
            cg = [p for p in g if p in core]
            rest = [p for p in g if p not in core]
            both = [cg[::2]+rest[::2],cg[1::2]+rest[1::2]]
            for part in both:
                child = K.copy()
                child[i] = tuple(part)
                todo.append(child)
    return ("single coloring" if nodes==1 else "covered by splitting"),nodes,leaves,None

tally, nodehist = Counter(), Counter()
samples = {}
total_nodes = total_leaves = 0
for j,idx in enumerate(order):
    if time.monotonic()-start > 260: break
    lens = tuple(map(int,L[idx]))
    status,nodes,leaves,detail = cover(lens)
    tally[status] += 1
    total_nodes += nodes
    total_leaves += leaves
    if status in ("single coloring","covered by splitting"):
        nodehist[nodes] += 1
    if status not in samples: samples[status] = (lens,nodes,detail)
    if status=="legal integral obstruction":
        print("Integral obstruction (NOT a fractional certificate):",lens,detail,flush=True)
        break
print("processed:",sum(tally.values()),"of",len(L),"counts:",dict(tally))
print("SAT calls:",total_nodes,"verified coloring leaves:",total_leaves)
print("completed cover sizes (SAT calls : bases):",sorted(nodehist.items()))
print("first example per outcome:",samples)
print("elapsed seconds:",round(time.monotonic()-start,1))
```
