```python
from functools import lru_cache
from itertools import product
import networkx as nx

# Verify a fixed list of six-set witnesses, without adaptive branching or
# dominance pruning. For each pruned case, check an integer matching certificate.
G = nx.Graph()
for i in range(5):
    u, v = 1+i, 6+i
    G.add_edges_from([(0,u), (11,v), (u,1+(i+1)%5), (v,6+(i+1)%5),
                      (u,v), (u,6+(i-1)%5)])
full = {tuple(p[i] for i in range(12))
        for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
spin = (0,2,3,4,5,1,7,8,9,10,6,11)
face, = [p for p in full if (p[0],p[1],p[2]) == (1,2,0)]
rot = {tuple(range(12))}
stack = list(rot)
while stack:
    p = stack.pop()
    for q in (spin,face):
        r = tuple(p[i] for i in q)
        if r not in rot:
            rot.add(r)
            stack.append(r)
assert rot <= full and (len(rot),len(full)) == (60,120)

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t-1)&s

def fixed_certificate(name, group, witnesses):
    owner = [-1]*4096
    reps, sizes = [], []
    for a in range(4096):
        if owner[a] != -1:
            continue
        o = {sum(1<<p[i] for i in range(12) if a>>i&1) for p in group}
        for b in o:
            assert owner[b] == -1
            owner[b] = len(reps)
        reps.append(a)
        sizes.append(len(o))
    n = len(reps)
    assert all(s in reps and s.bit_count()==6 for s in witnesses)
    edges = sorted({(owner[b],j) for j,a in enumerate(reps)
                    for b in submasks(a) if b!=a})
    hits = {s: {t: sum(1<<i for i in {owner[t|b] for b in submasks(4095^s)})
                for t in submasks(s)} for s in witnesses}
    print(name, "orbit count", n, "witness masks and orbit sizes",
          [(s,sizes[owner[s]]) for s in witnesses], flush=True)

    @lru_cache(None)
    def certified_width(av):
        v = [w if (av>>i)&1 else 0 for i,w in enumerate(sizes)]
        live = [(i,j) for i,j in edges if v[i] and v[j]]
        D = nx.DiGraph()
        src, dst = 2*n, 2*n+1
        D.add_nodes_from((src,dst))
        for i,w in enumerate(v):
            if w:
                D.add_edge(src,i,capacity=w)
                D.add_edge(n+i,dst,capacity=w)
        for i,j in live:
            D.add_edge(i,n+j,capacity=4097)
        R = nx.algorithms.flow.preflow_push(D,src,dst)
        out, inc = [0]*n, [0]*n
        for i,j in live:
            x = R[i][n+j]["flow"]
            assert isinstance(x,int) and x>=0
            out[i] += x
            inc[j] += x
        assert all(max(x,y)<=w for x,y,w in zip(out,inc,v))
        # Match distinct copies on each side. The resulting chains cover
        # all available orbit copies, giving this upper bound.
        bound = sum(v)-sum(out)
        reach, todo = {src}, [src]
        while todo:
            u = todo.pop()
            for b,d in R[u].items():
                if b not in reach and d["flow"]<d["capacity"]:
                    reach.add(b)
                    todo.append(b)
        anti = {i for i,w in enumerate(v) if w and i in reach and n+i not in reach}
        assert not any(i in anti and j in anti for i,j in live)
        assert sum(v[i] for i in anti)==bound
        return bound

    root = (1<<n)-1
    frontier = [((),root)]
    for s in witnesses:
        nxt, interior, extreme = [], [], []
        for prefix,av in frontier:
            for t,h in sorted(hits[s].items()):
                child = av & ~h
                w = certified_width(child)
                (extreme if t in (0,s) else interior).append(w)
                if w>792:
                    nxt.append((prefix+(t,),child))
        print("S",s,"parent count",len(frontier),"trace choices checked",
              len(interior)+len(extreme),"max width with nonempty proper missing trace",
              max(interior,default=None),"widths for empty/full choices",extreme,
              "surviving missing-trace tuples",[p for p,a in nxt],flush=True)
        frontier = nxt
    assert not frontier
    print(name,"fixed-witness infeasibility certified; distinct width certificates",
          certified_width.cache_info().currsize,flush=True)

fixed_certificate("full",full,(243,374))
fixed_certificate("rotations",rot,(243,246,359))
```
