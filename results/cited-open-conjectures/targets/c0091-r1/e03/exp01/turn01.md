```python
from pathlib import Path
src = r'''
import itertools as it
import networkx as nx
from collections import Counter, defaultdict
from pysat.solvers import Glucose4

def fingerprint(g):
    return tuple(sorted(tuple(sorted((d, g.degree(w)) for w,d in ds.items()))
                        for _,ds in nx.all_pairs_shortest_path_length(g)))

class Types:
    def __init__(self):
        self.b = defaultdict(list)
        self.graphs = []
    def add(self,g):
        bucket = self.b[fingerprint(g)]
        if any(nx.is_isomorphic(g,h) for h in bucket):
            return False
        bucket.append(g)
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
            j = n-2-i
            for g,h in it.product(levels[i],levels[j]):
                for (a,b),(c,d) in it.product(g.edges(),h.edges()):
                    u = nx.disjoint_union(g,h)
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)])
                    out.add(u)
        levels[n] = out.graphs
    return levels

def deleted_sets(g):
    for v in g:
        for a,b in it.combinations(g[v],2):
            if not g.has_edge(a,b):
                yield (a,v,b)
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
            yield len(rem),nx.convert_node_labels_to_integers(h, ordering='sorted')

def cnf(adj,k):
    idx = lambda v,a: 1+k*v+a
    clauses = []
    pairs = list(it.combinations(range(k),2))
    triples = list(it.permutations(range(k),3))
    for v,nbr in enumerate(adj):
        clauses.append([idx(v,a) for a in range(k)])
        clauses.extend([-idx(v,a),-idx(v,b)] for a,b in pairs)
        for w in nbr:
            if w>v:
                clauses.extend([-idx(v,a),-idx(w,a)] for a in range(k))
        if len(nbr)==3:
            u,w,z = nbr
            clauses.extend([-idx(u,a),-idx(w,a),-idx(z,a)] for a in range(k))
            clauses.extend([-idx(u,a),-idx(w,b),-idx(z,c)] for a,b,c in triples)
        else:
            assert len(nbr)==1
    return clauses

def patterns():
    pats = []
    for p in it.product(range(4),repeat=5):
        if any(p[i]==p[(i+1)%5] for i in range(5)): continue
        if tuple(dict.fromkeys(p))!=tuple(range(len(set(p)))): continue
        pats.append(p)
    assert Counter(len(set(p)) for p in pats)=={3:5,4:5}
    return sorted(pats,key=lambda p:(-len(set(p)),p))
PATS = patterns()
ORDERS = [(0,)+s for s in it.permutations(range(1,5)) if s[0]<s[-1]]
RAINBOW = (0,1,2,3,4)

class Cap:
    def __init__(self,g):
        self.n = n = len(g)
        self.ports = ports = sorted(v for v in g if g.degree(v)==2)
        assert len(ports)==5
        self.adj = [sorted(g[v]) for v in range(n)] + [[v] for v in ports]
        for j,v in enumerate(ports): self.adj[v].append(n+j)
        self.sol = {k:Glucose4(bootstrap_with=cnf(self.adj,k)) for k in (4,5)}
    def solve(self,k,order,p):
        ass = []
        n = self.n
        for i,j in enumerate(order):
            v = self.ports[j]
            a,b = p[i-1],p[(i+1)%5]
            ass.append(1+k*(n+j)+p[i])
            forbidden = (a,) if a==b else (x for x in range(k) if x not in (a,b))
            ass.extend(-(1+k*v+x) for x in forbidden)
        s = self.sol[k]
        if not s.solve(assumptions=ass): return None
        m = s.get_model()
        c = [next(a for a in range(k) if m[k*v+a]>0) for v in range(n+5)]
        adj = self.closed(order)
        assert all(c[n+j]==p[i] for i,j in enumerate(order))
        assert all(c[v] not in {c[w] for w in nbr} and len({c[w] for w in nbr})==2
                   for v,nbr in enumerate(adj))
        return c
    def closed(self,order):
        n = self.n
        adj = [a.copy() for a in self.adj]
        for i,j in enumerate(order):
            adj[n+j].extend((n+order[i-1],n+order[(i+1)%5]))
        return adj
    def close(self):
        for s in self.sol.values(): s.delete()

def test(g,stats):
    x = Cap(g)
    try:
        for o in ORDERS:
            witness = x.solve(5,o,RAINBOW)
            if witness is None:
                stats['rainbow UNSAT']+=1
                continue
            for t,p in enumerate(PATS,1):
                if x.solve(4,o,p) is not None:
                    stats[t]+=1
                    break
            else:
                adj = x.closed(o)
                clauses = cnf(adj,4)
                with Glucose4(bootstrap_with=clauses,with_proof=True) as s:
                    assert not s.solve()
                    proof = s.get_proof()
                print('HIT adjacency',adj,'five',witness,'unrestricted four CNF clauses',
                      len(clauses),'DRAT lines',len(proof),flush=True)
                import zlib,base64
                print('DRAT zlib/base64',base64.b64encode(zlib.compress(
                    ('\n'.join(proof)+'\n').encode())).decode(),flush=True)
                return True
        return False
    finally:
        x.close()
'''
f = Path('pentcap_4a1_search.py')
if not f.exists():
    with f.open('x') as out: out.write(src)
else:
    assert f.read_text()==src
import pentcap_4a1_search as m
from collections import Counter
import shutil, time
start=time.monotonic()
print('geng availability:',[(s,shutil.which(s)) for s in ('geng','nauty-geng')],flush=True)
levels=m.parents_upto(12)
print('parent counts:',{n:len(gs) for n,gs in levels.items()},flush=True)
types=m.Types()
eligible=Counter()
for n,gs in levels.items():
    for g in gs:
        for d,h in m.caps(g):
            eligible[n,d]+=1
            types.add(h)
print('eligible deletions (parent order, deleted size):',sorted(eligible.items()),flush=True)
print('distinct cap counts:',sorted(Counter(map(len,types.graphs)).items()),flush=True)
print('four-pattern test order:',m.PATS,flush=True)
stats={}
for g in sorted(types.graphs,key=len):
    if m.test(g,stats.setdefault(len(g),Counter())): break
else:
    print('NO HIT',flush=True)
print('per cap order: rainbow UNSAT or index of first extending four-pattern:',
      {n:dict(c) for n,c in stats.items()},flush=True)
print('seconds',round(time.monotonic()-start,2))
```
