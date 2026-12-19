```python
import itertools as it
import random, time
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = time.monotonic()
B = nx.icosahedral_graph()
def edge(u, v): return (min(u,v), max(u,v))
BE = sorted(edge(u,v) for u,v in B.edges())
mid = {e:12+i for i,e in enumerate(BE)}
faces = [(a,b,c) for a,b,c in it.combinations(range(12),3)
         if B.has_edge(a,b) and B.has_edge(a,c) and B.has_edge(b,c)]
M = nx.Graph()
for (a,b),m in mid.items(): M.add_edges_from([(a,m),(b,m)])
for a,b,c in faces:
    x,y,z = mid[a,b],mid[b,c],mid[a,c]
    M.add_edges_from([(x,y),(y,z),(z,x)])
ME = sorted(edge(u,v) for u,v in M.edges())
ei = {e:i for i,e in enumerate(ME)}
assert (len(M),len(ME),len(faces)) == (42,120,20)
cycles = []
def dfs(v, path, used, es):
    for u in M[v]:
        if u == path[0]:
            if len(path) in (3,5,7) and path[1]<v:
                cycles.append(es+(ei[edge(v,u)],))
        elif u>path[0] and u not in used and len(path)<7:
            dfs(u,path+[u],used|{u},es+(ei[edge(v,u)],))
for v in M: dfs(v,[v],{v},())

rots = []
for r in nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter():
    t = tuple(r[i] for i in range(12))
    t2 = tuple(t[t[i]] for i in range(12))
    if t >= t2 or any(t[t2[i]]!=i for i in range(12)): continue
    R = t + tuple(mid[edge(t[a],t[b])] for a,b in BE)
    eo = sorted({tuple(sorted({ei[edge(u,v)],ei[edge(R[u],R[v])],
                             ei[edge(R[R[u]],R[R[v]])]})) for u,v in ME})
    vo = sorted({tuple(sorted((v,R[v],R[R[v]]))) for v in range(42)})
    oid = {e:i for i,o in enumerate(eo) for e in o}
    pats = {sum(1<<j for j in {oid[e] for e in C}) for C in cycles}
    bad = []
    for p in sorted(pats,key=lambda p:(p.bit_count(),p)):
        if not any((p&q)==q for q in bad): bad.append(p)
    by = [[p for p in bad if p>>i&1] for i in range(40)]
    rots.append((t,eo,vo,oid,bad,by))
rots.sort()
assert len(rots)==10

# Try common mesh labelings; the log does not specify the orbit-to-bit table.
top = [min(B[0])]
for _ in range(4):
    top.append(min(v for v in B[top[-1]] if v in B[0] and v not in top))
bot = [next(v for v in B[top[i]] if v!=0 and v in B[top[(i+1)%5]])
       for i in range(5)]
pole = (set(B)-{0}-set(top)-set(bot)).pop()
orders = {tuple(range(12)),tuple(B),tuple(nx.bfs_tree(B,0))}
for rev in [bot,bot[::-1]]:
    for j in range(5):
        d = rev[j:]+rev[:j]
        orders.update(map(tuple,([0]+top+d+[pole],[0,pole]+top+d,
                                 top+d+[0,pole],[0]+top+[pole]+d,
                                 [0]+list(it.chain.from_iterable(zip(top,d)))+[pole])))
streams = set()
for o in orders:
    ix = {v:i for i,v in enumerate(o)}
    norm = lambda e: edge(ix[e[0]],ix[e[1]])
    for be in [sorted(BE,key=norm),[edge(a,b) for a,b in B.edges()],
               list(dict.fromkeys(edge(a,b) for a in o for b in B[a]))]:
        mids = [mid[e] for e in be]
        for verts in [list(o)+mids,mids+list(o)]:
            rank = {v:i for i,v in enumerate(verts)}
            sortkey = lambda e: edge(rank[e[0]],rank[e[1]])
            seq = sorted(ME,key=sortkey)
            streams.add(tuple(ei[e] for e in seq))
            streams.add(tuple(ei[e] for e in sorted(seq,key=lambda e:e[0]>=12)))
        streams.add(tuple([ei[edge(v,mid[e])] for e in be
                           for v in sorted(e,key=ix.get)] +
                          [ei[e] for e in seq if e[0]>=12]))
streams.add(tuple(ei[edge(a,b)] for a,b in M.edges()))
raw = 0x555617196d
seen = set()
stats = Counter()
found = None
def check(idx, mask, source):
    global found
    t,eo,vo,oid,bad,by = rots[idx]
    if (idx,mask) in seen: return
    seen.add((idx,mask))
    if any((p&mask)==p for p in bad): return
    if any(not any((p & (mask|1<<j))==p for p in by[j])
           for j in range(40) if not mask>>j&1): return
    H = nx.Graph()
    H.add_nodes_from(range(42))
    H.add_edges_from(ME[d] for j,o in enumerate(eo) if mask>>j&1 for d in o)
    if nx.is_bipartite(H): return
    stats[source+" LP"] += 1
    vi = {v:i for i,o in enumerate(vo) for v in o}
    rows = set()
    for I in nx.find_cliques(nx.complement(H)):
        row = [0]*14
        for v in I: row[vi[v]]+=1
        rows.add(tuple(row))
    C = np.array(sorted(rows),dtype=int)
    res = linprog(-np.ones(14),A_ub=C,b_ub=np.full(len(C),29),method="highs")
    assert res.success
    if abs(res.fun+22)>1e-7: return
    w = np.rint(res.x).astype(int)
    if sum(w)!=22 or max(C@w)!=29:
        rr = milp(np.zeros(14),integrality=np.ones(14),bounds=Bounds(0,22),
                  constraints=[LinearConstraint(C,-np.inf,29),
                               LinearConstraint(np.ones((1,14)),22,22)])
        if not rr.success: return
        w = np.rint(rr.x).astype(int)
    assert min(w)>=0 and sum(w)==22 and max(C@w)==29
    found = (source,t,hex(mask),[int(w[vi[v]]) for v in range(42)],
             len(rows),H.number_of_edges())
    print("CERTIFIED SEED (source, base rotation, sorted orbit mask, vertex weights, "
          "distinct maximal-set orbit rows, edges):",found,flush=True)

for idx,(_,eo,vo,oid,bad,by) in enumerate(rots):
    for stream in sorted(streams):
        order = list(dict.fromkeys(oid[e] for e in stream))
        for order2 in (order,order[::-1]):
            m = sum(1<<o for j,o in enumerate(order2) if raw>>j&1)
            for mm in (m,m^((1<<40)-1)):
                check(idx,mm,"log-mask convention")
                if found: break
            if found: break
        if found: break
    if found: break
print("number of orderings, minimal forbidden patterns, direct screens:",
      len(streams),len(rots[0][4]),len(seen),dict(stats),flush=True)

# If numbering is not recovered, search for a weight-verified replacement
# on precisely the same mesh; keep its provenance distinct.
rng = random.Random(1903)
idx = 0
_,eo,vo,oid,bad,by = rots[idx]
while not found and time.monotonic()-start < 240:
    order = list(range(40)); rng.shuffle(order)
    m = 0
    for j in order:
        n = m | (1<<j)
        if not any((p&n)==p for p in by[j]): m=n
    if m.bit_count()==raw.bit_count():
        check(idx,m,"independent maximal-mask search")
print("END",dict(stats),"found",bool(found),flush=True)
```
