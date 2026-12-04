```python
from pathlib import Path
import tempfile, shutil, importlib.util, os, sys

work = Path(tempfile.mkdtemp(prefix="fourport-"))
print("WORK", work, "CWD", Path.cwd(), flush=True)
print("TOOLS", {x: shutil.which(x) for x in
      ("geng", "nauty-geng", "genreg", "snarkhunter", "labelg", "nauty-labelg",
       "dreadnaut", "gcc", "g++")}, flush=True)
print("MODULES", {x: importlib.util.find_spec(x) is not None for x in
      ("pynauty", "igraph", "sage", "pysat", "numba")}, flush=True)
if Path.cwd() not in (Path("/"), Path.home()):
    files = []
    for root, dirs, names in os.walk("."):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for n in names:
            if n.endswith((".g6", ".s6", ".scd", ".g6.gz", ".s6.gz")) or "cubic" in n.lower():
                files.append(str(Path(root) / n))
        if len(files) >= 70:
            break
    print("CENSUS_FILES", files[:70], flush=True)

src = r'''
from itertools import product, permutations, combinations
import networkx as nx
from pysat.solvers import Solver

def canon(w):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in w)

states = sorted({canon(w) for w in product(range(4), repeat=8)
                 if all(w[i] != w[i+4] for i in range(4))})
assert len(states) == 868
index = {w:i for i,w in enumerate(states)}
perms = list(permutations(range(4)))
reverse_maps = [[index[canon(tuple(w[4+i] for i in p) + tuple(w[i] for i in p))]
                 for w in states] for p in perms]

def reverse_rel(r, j):
    ans = 0
    while r:
        b = r & -r
        ans |= 1 << reverse_maps[j][b.bit_length()-1]
        r ^= b
    return ans

def formula(g, ports, k):
    n = len(g)
    assert set(g) == set(range(n))
    def x(v,c):
        return 1 + k*v + c
    adj = [list(g[v]) for v in range(n)] + [[] for _ in ports]
    for i,v in enumerate(ports):
        adj[v].append(n+i)
        adj[n+i].append(v)
    cnf = []
    for v,nb in enumerate(adj):
        row = [x(v,c) for c in range(k)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
        for u in nb:
            if v < u:
                cnf.extend([-x(v,c),-x(u,c)] for c in range(k))
    top = k*len(adj)
    pair = {}
    for nb in adj[:n]:
        assert len(nb) == 3
        cnf.extend([-x(u,c) for u in nb] for c in range(k))
        eq = []
        for a,b in combinations(sorted(nb),2):
            if (a,b) not in pair:
                top += 1
                pair[a,b] = top
                cnf.extend([-top,-x(a,c),x(b,c)] for c in range(k))
            eq.append(pair[a,b])
        cnf.append(eq)
    return cnf,x

def relation(g, ports):
    cnf,x = formula(g,ports,4)
    boundary = list(ports) + list(range(len(g),len(g)+4))
    r = 0
    with Solver(name='g4', bootstrap_with=cnf) as s:
        for i,w in enumerate(states):
            if s.solve(assumptions=[x(v,c) for v,c in zip(boundary,w)]):
                r |= 1 << i
    return r

def graph6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

def getgad(g, e):
    h = g.copy()
    h.remove_nodes_from(e)
    ps = sorted(v for v,d in h.degree() if d == 2)
    if len(ps) != 4 or not nx.is_connected(h):
        return None
    ids = {v:i for i,v in enumerate(sorted(h))}
    out = nx.Graph()
    out.add_nodes_from(range(len(h)))
    out.add_edges_from((ids[u],ids[v]) for u,v in h.edges())
    return out, tuple(ids[v] for v in ps)

def join(a,pa,b,pb,p):
    g = nx.disjoint_union(a,b)
    g.add_edges_from((pa[i],len(a)+pb[p[i]]) for i in range(4))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    return g

def witness(g,k):
    cnf,x = formula(g,(),k)
    cnf.append([x(0,0)])
    cnf.append([x(next(iter(g[0])),1)])
    with Solver(name='g4', bootstrap_with=cnf) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
    w = [next(c for c in range(k) if x(v,c) in m) for v in range(len(g))]
    assert all(w[u]!=w[v] for u,v in g.edges())
    assert all(len({w[u] for u in g[v]}) == 2 for v in g)
    return w
'''
(work / "fp.py").write_text(src)
sys.path.insert(0,str(work))
from fp import *
from collections import Counter
import pickle

def gp(n,k):
    g = nx.Graph()
    g.add_nodes_from(range(2*n))
    for i in range(n):
        g.add_edges_from([(i,(i+1)%n),(i,n+i),(n+i,n+(i+k)%n)])
    return g

seeds = [g for g in nx.graph_atlas_g() if len(g)>=4 and nx.is_connected(g)
         and all(d==3 for _,d in g.degree())]
seeds += [gp(n,k) for n in range(4,10) for k in range(1,(n+1)//2)]
seeds += [nx.heawood_graph(),nx.moebius_kantor_graph(),nx.pappus_graph(),
          nx.frucht_graph(),nx.tutte_c(graph) if False else nx.desargues_graph()]
seeds = [g for g in seeds if len(g)<=18]
bad = nx.from_graph6_bytes(b"FFqbG")
buckets = {}
rows = []
for g in seeds:
    for e in g.edges():
        t = getgad(g,e)
        if t is None:
            continue
        h,ps = t
        key = (len(h),nx.weisfeiler_lehman_graph_hash(h))
        bucket = buckets.setdefault(key,[])
        if any(nx.is_isomorphic(h,old) for old in bucket):
            continue
        bucket.append(h)
        if nx.isomorphism.GraphMatcher(h,bad).subgraph_is_monomorphic():
            continue
        rows.append((graph6(h),ps,relation(h,ps)))
(work / "pilot.pkl").write_bytes(pickle.dumps(rows))
print("PILOT retained gadgets by order", sorted(Counter(len(nx.from_graph6_bytes(s.encode()))
      for s,_,_ in rows).items()), flush=True)
graphs = [nx.from_graph6_bytes(s.encode()) for s,_,_ in rows]
rev = [[reverse_rel(r,j) for j in range(24)] for _,_,r in rows]
npairs = zeros = 0
smallest = None
first_empty = None
for i,(sa,pa,ra) in enumerate(rows):
    for j in range(i+1):
        sb,pb,rb = rows[j]
        if len(graphs[i])+len(graphs[j]) < 20:
            continue
        for z,rr in enumerate(rev[j]):
            npairs += 1
            q = (ra & rr).bit_count()
            if smallest is None or q < smallest[0]:
                smallest = (q,sa,pa,sb,pb,perms[z])
            if not q:
                zeros += 1
                if first_empty is None:
                    first_empty = (i,j,z)
print("PILOT exact ordered relation sizes", sorted(set(r.bit_count() for _,_,r in rows)))
print("PILOT unordered gadget pairs with 24 labelled bijections:", npairs,
      "empty:", zeros, "minimum intersection:", smallest, flush=True)
if first_empty is not None:
    i,j,z = first_empty
    sa,pa,ra = rows[i]
    sb,pb,rb = rows[j]
    g = join(graphs[i],pa,graphs[j],pb,perms[z])
    w = witness(g,5)
    if w is None:
        w = witness(g,len(g))
    print("FIRST EMPTY", (sa,pa,sb,pb,perms[z]), "relations",hex(ra),hex(rev[j][z]),
          "witness", w, "adjacency", [sorted(g[v]) for v in range(len(g))], flush=True)
```
