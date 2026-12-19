```python
import itertools as it
import pickle
import tempfile
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

work = Path(tempfile.mkdtemp(prefix="bridge_profiles_", dir="."))
print("workspace", work.resolve(), flush=True)

src = r'''
import itertools as it
from collections import defaultdict
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

# A low root is represented by A; exchanging A and B supplies its mirror.
P = [(0,x,y) for x in (1,2) for y in (1,2,3)]
P += [(2,0,y) for y in (1,2,3)] + [(3,x,0) for x in (1,2)]
def signature_names(m):
    return ["ABCD"[c]+str(x)+str(y) for i,(c,x,y) in enumerate(P) if m>>i&1]

def small_graphs():
    # Open-ear decomposition of a 2-connected graph, starting at a cycle.
    # An ear increases surplus |E|-|V| by exactly one.
    batches = [defaultdict(list) for _ in range(6)]
    def add(g):
        s = g.number_of_edges()-len(g)
        key = (len(g), nx.weisfeiler_lehman_graph_hash(g, iterations=4))
        bucket = batches[s][key]
        if not any(nx.is_isomorphic(g,h) for h in bucket):
            bucket.append(g)
    for n in range(3,11):
        add(nx.cycle_graph(n))
    out = []
    for s,batch in enumerate(batches):
        for bucket in batch.values():
            for g in bucket:
                out.append(g)
                n = len(g)
                ports = [v for v in g if g.degree(v)==2]
                for a,b in it.combinations(ports,2):
                    for k in range(int(g.has_edge(a,b)), 11-n):
                        h = g.copy()
                        nx.add_path(h,[a,*range(n,n+k),b])
                        add(h)
    return out

def orbit_reps(items, perms):
    todo = set(items)
    reps = []
    while todo:
        r = min(todo)
        reps.append(r)
        todo.difference_update(p[r] for p in perms)
    return reps

def library():
    lib = []
    closed = []
    for g in small_graphs():
        name = "g6:" + nx.to_graph6_bytes(g,header=False).strip().decode()
        ports = [v for v in g if g.degree(v)==2]
        if not ports:
            closed.append((name,g))
            continue
        perms = list(GraphMatcher(g,g).isomorphisms_iter())
        lib.append((name,g,ports,orbit_reps(ports,perms)))
    pairs = list(it.combinations(range(5),2))
    E = [(i,j) for i,j in it.combinations(range(10),2)
         if set(pairs[i]).isdisjoint(pairs[j])]
    perms = []
    for p in it.permutations(range(5)):
        v = [pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        perms.append([E.index(tuple(sorted((v[a],v[b])))) for a,b in E])
    todo = set(range(1,1<<15))
    while todo:
        m = min(todo)
        I = [i for i in range(15) if m>>i&1]
        images = [sum(1<<p[i] for i in I) for p in perms]
        todo.difference_update(images)
        stab = [p for p,t in zip(perms,images) if t==m]
        g = nx.Graph()
        g.add_nodes_from(range(10+len(I)))
        for i,(a,b) in enumerate(E):
            if i in I:
                nx.add_path(g,[a,10+I.index(i),b])
            else:
                g.add_edge(a,b)
        lib.append(("P:%04x"%m,g,list(range(10,len(g))),
                    [10+I.index(i) for i in orbit_reps(I,stab)]))
    return lib,closed

def base_cnf(g):
    n=len(g)
    d=dict(nx.all_pairs_shortest_path_length(g))
    V=lambda v,c: 1+4*v+c
    cl=[]
    for v in range(n):
        row=[V(v,c) for c in range(4)]
        cl.append(row)
        cl.extend([-a,-b] for a,b in it.combinations(row,2))
    for a,b in it.combinations(range(n),2):
        for c,h in enumerate((1,1,2,3)):
            if d[a][b]<=h:
                cl.append([-V(a,c),-V(b,c)])
    return cl,d

def bare(g,roots):
    cl,d=base_cnf(g)
    n=len(g)
    V=lambda v,c: 1+4*v+c
    aux=4*n
    tests={}
    for r in roots:
        exact={}
        for c,cap in ((2,2),(3,3)):
            for h in range(cap+1):
                req=[-V(v,c) for v in g if d[r][v]<h]
                if h<cap:
                    aux+=1
                    cl.append([-aux]+[V(v,c) for v in g if d[r][v]==h])
                    req.append(aux)
                exact[c,h]=req
        tests[r]=[[V(r,c)]+exact[2,x]+exact[3,y] for c,x,y in P]
    with Minisat22(bootstrap_with=cl) as sol:
        return {r:sum(1<<i for i,a in enumerate(aa) if sol.solve(assumptions=a))
                for r,aa in tests.items()}

def mins(ms):
    ans=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(m & t == t for t in ans):
            ans.append(m)
    return ans
'''
(work/"bridge.py").write_text(src)
exec(src)
lib,closed=library()
print("small counts by order (including portless):",
      sorted(Counter(len(g) for k,g in closed).items()),
      "port-bearing:",sorted(Counter(len(g) for k,g,_,_ in lib if k.startswith("g6:")).items()),
      flush=True)
print("subdivision block and root-orbit counts:",
      sum(k.startswith("P:") for k,g,ps,rs in lib),
      sum(len(rs) for k,g,ps,rs in lib if k.startswith("P:")),flush=True)

bad=[]
for k,g in closed:
    cl,_=base_cnf(g)
    with Minisat22(bootstrap_with=cl) as sol:
        if not sol.solve():
            bad.append((k,nx.is_isomorphic(g,nx.petersen_graph())))
print("portless UNSAT:",bad,flush=True)

rows=[]
for j,(k,g,ps,rs) in enumerate(lib):
    sig=bare(g,rs)
    rows.extend((j,r,m) for r,m in sig.items())
with (work/"base.pkl").open("wb") as f:
    pickle.dump((lib,rows),f)
for label,sub in [("one-port seeds",[t for t in rows if len(lib[t[0]][2])==1]),
                  ("all bare rooted blocks",rows)]:
    w={m:(lib[j][0],r) for j,r,m in reversed(sub)}
    print(label,"root orbits",len(sub),"signature types",len(w),
          "minimal",[(hex(m),signature_names(m),w[m]) for m in mins(w)],flush=True)
```
