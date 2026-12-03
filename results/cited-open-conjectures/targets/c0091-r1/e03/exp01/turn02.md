```python
from pathlib import Path
from types import SimpleNamespace
from collections import Counter, defaultdict
import runpy, shutil, time

path = Path("pentcap_4a1_search.py").resolve()
if not path.is_file():
    # Standalone fallback if the previous run's working directory was not retained.
    src = r'''
import itertools as it
import networkx as nx
from collections import Counter, defaultdict
from pysat.solvers import Glucose4

class Types:
    def __init__(self):
        self.b = defaultdict(list)
        self.graphs = []
    def add(self,g):
        key = tuple(sorted(tuple(sorted((d,g.degree(w)) for w,d in ds.items()))
                           for _,ds in nx.all_pairs_shortest_path_length(g)))
        if any(nx.is_isomorphic(g,h) for h in self.b[key]): return False
        self.b[key].append(g)
        self.graphs.append(g)
        return True

def parents_upto(limit):
    levels = {4:[nx.complete_graph(4)]}
    for n in range(6,limit+1,2):
        out = Types()
        for g in levels[n-2]:
            for (a,b),(c,d) in it.combinations(g.edges(),2):
                h = g.copy()
                h.remove_edges_from([(a,b),(c,d)])
                h.add_edges_from([(a,n-2),(b,n-2),(c,n-1),(d,n-1),(n-2,n-1)])
                out.add(h)
        for g in levels.get(n-4,[]):
            a,b,c,d = range(n-4,n)
            for x,y in g.edges():
                h = g.copy()
                h.remove_edge(x,y)
                h.add_edges_from([(x,a),(y,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
                out.add(h)
        for i in range(4,(n-2)//2+1,2):
            for g,h in it.product(levels[i],levels[n-2-i]):
                for (a,b),(c,d) in it.product(g.edges(),h.edges()):
                    u = nx.union(g,nx.relabel_nodes(h,{v:v+i for v in h}))
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)])
                    out.add(u)
        levels[n] = out.graphs
    return levels

def deleted_sets(g):
    for v in g:
        for a,b in it.combinations(g[v],2):
            if b not in g[a]: yield (a,v,b)
    for a in g:
        for b in g[a]:
            if b<=a: continue
            for c in g[b]:
                if c<=a or c in g[a]: continue
                for d in g[c]:
                    if d<=a or d==b or d in g[a] or d in g[b]: continue
                    for e in g[d]:
                        if e>b and e in g[a] and e not in g[b] and e not in g[c]:
                            yield (a,b,c,d,e)

def caps(g):
    for rem in deleted_sets(g):
        outside = [w for v in rem for w in g[v] if w not in rem]
        if len(outside)!=5 or len(set(outside))!=5: continue
        h = g.copy()
        h.remove_nodes_from(rem)
        if nx.is_connected(h):
            yield len(rem),nx.convert_node_labels_to_integers(h,ordering="sorted")

PATS = sorted((p for p in it.product(range(4),repeat=5)
               if all(p[i]!=p[i-1] for i in range(5))
               and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))),
              key=lambda p:(-len(set(p)),p))
ORDERS = [(0,)+s for s in it.permutations(range(1,5)) if s[0]<s[-1]]
RAINBOW = (0,1,2,3,4)

def cnf(adj,k):
    idx = lambda v,a: 1+k*v+a
    out = []
    for v,nbr in enumerate(adj):
        out.append([idx(v,a) for a in range(k)])
        out.extend([-idx(v,a),-idx(v,b)] for a,b in it.combinations(range(k),2))
        for w in nbr:
            if w>v: out.extend([-idx(v,a),-idx(w,a)] for a in range(k))
        if len(nbr)==3:
            u,w,z = nbr
            out.extend([-idx(u,a),-idx(w,a),-idx(z,a)] for a in range(k))
            out.extend([-idx(u,a),-idx(w,b),-idx(z,c)] for a,b,c in it.permutations(range(k),3))
        else:
            assert len(nbr)==1
    return out

class Cap:
    def __init__(self,g):
        self.n = n = len(g)
        self.ports = ports = sorted(v for v in g if g.degree(v)==2)
        assert len(ports)==5
        self.adj = [sorted(g[v]) for v in range(n)] + [[v] for v in ports]
        for j,v in enumerate(ports): self.adj[v].append(n+j)
        self.sol = {k:Glucose4(bootstrap_with=cnf(self.adj,k)) for k in (4,5)}
    def closed(self,o):
        n = self.n
        a = [row.copy() for row in self.adj]
        for i,j in enumerate(o): a[n+j].extend((n+o[i-1],n+o[(i+1)%5]))
        return a
    def solve(self,k,o,p):
        n = self.n
        ass = []
        for i,j in enumerate(o):
            v = self.ports[j]
            a,b = p[i-1],p[(i+1)%5]
            ass.append(1+k*(n+j)+p[i])
            forbidden = (a,) if a==b else [d for d in range(k) if d not in (a,b)]
            ass.extend(-(1+k*v+d) for d in forbidden)
        s = self.sol[k]
        if not s.solve(assumptions=ass): return None
        pos = set(d for d in s.get_model() if d>0)
        c = [next(a for a in range(k) if 1+k*v+a in pos) for v in range(n+5)]
        assert all(c[n+j]==p[i] for i,j in enumerate(o))
        for v,row in enumerate(self.closed(o)):
            seen = {c[w] for w in row}
            assert c[v] not in seen and len(seen)==2
        return c
    def close(self):
        for s in self.sol.values(): s.delete()

def test(g,stats):
    x = Cap(g)
    try:
        for o in ORDERS:
            w = x.solve(5,o,RAINBOW)
            if w is None:
                stats['rainbow UNSAT']+=1
                continue
            for i,p in enumerate(PATS,1):
                if x.solve(4,o,p) is not None:
                    stats[i]+=1
                    break
            else:
                import base64,zlib
                adj = x.closed(o)
                f = cnf(adj,4)
                with Glucose4(bootstrap_with=f,with_proof=True) as s:
                    assert not s.solve()
                    proof = s.get_proof()
                print("HIT adjacency",adj,"five",w,"unfixed four CNF clauses",len(f),
                      "DRAT lines",len(proof),flush=True)
                print("DRAT zlib/base64",base64.b64encode(zlib.compress(
                    ("\n".join(proof)+"\n").encode())).decode(),flush=True)
                return True
        return False
    finally:
        x.close()
'''
    with path.open("x") as out:
        out.write(src)

m = SimpleNamespace(**runpy.run_path(str(path)))
start = time.monotonic()
print("geng availability:", [(s,shutil.which(s)) for s in ("geng","nauty-geng")], flush=True)
levels = m.parents_upto(12)
counts = {n:len(gs) for n,gs in levels.items()}
print("parent counts:",counts,flush=True)
assert counts == {4:1,6:2,8:5,10:19,12:85}
assert len(m.ORDERS)==12 and Counter(len(set(p)) for p in m.PATS)=={3:5,4:5}
types = m.Types()
eligible = Counter()
for n,gs in levels.items():
    for g in gs:
        for d,h in m.caps(g):
            eligible[n,d] += 1
            types.add(h)
print("eligible deletions (parent order, deleted size):",sorted(eligible.items()),flush=True)
by_size = defaultdict(list)
for h in types.graphs:
    by_size[len(h)].append(h)
print("distinct caps:",{n:len(gs) for n,gs in sorted(by_size.items())},flush=True)
print("four-pattern order:",m.PATS,flush=True)
total = Counter()
for n,gs in sorted(by_size.items()):
    stats = Counter()
    for g in gs:
        if m.test(g,stats):
            raise SystemExit
    assert sum(stats.values())==12*len(gs)
    print("cap order",n,"rainbow UNSAT or index of first four-extension:",dict(stats),flush=True)
    total.update(stats)
print("NO HIT. Orders:",sum(total.values()),"rainbow feasible:",
      sum(total.values())-total["rainbow UNSAT"],"aggregate:",dict(total),
      "seconds:",round(time.monotonic()-start,2),flush=True)
```
