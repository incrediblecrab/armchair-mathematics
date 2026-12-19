```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (1, 1, 2, 3)

def packing_cnf(g):
    vs = sorted(g)
    x = {(v,c): 4*i+c+1 for i,v in enumerate(vs) for c in range(4)}
    clauses = []
    for v in vs:
        clauses.append([x[v,c] for c in range(4)])
        clauses.extend([-x[v,c], -x[v,k]] for c,k in combinations(range(4),2))
        for u,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if u > v:
                clauses.extend([-x[v,c],-x[u,c]] for c,r in enumerate(R) if d <= r)
    return x, clauses

profiles = [p for p in product(*(range(r+1) for r in R)) if p.count(0) == 1]

def table(g,root):
    assert nx.is_connected(g) and all(d == 3-(v==root) for v,d in g.degree())
    x,cl = packing_cnf(g)
    d = nx.single_source_shortest_path_length(g,root)
    aux = 4*len(g)
    shell = {}
    for c,r in enumerate(R):
        for k in range(r):
            aux += 1
            shell[c,k] = aux
            cl.append([-aux]+[x[v,c] for v in g if d[v]==k])
    out = []
    with Solver(name='g3', bootstrap_with=cl) as s:
        for p in profiles:
            a = [-x[v,c] for v in g for c,k in enumerate(p) if d[v]<k]
            a += [shell[c,k] for c,k in enumerate(p) if k<R[c]]
            if s.solve(assumptions=a):
                out.append(p)
    return tuple(out)

cap = nx.Graph()
for cyc in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(cap,cyc)
cap.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
J = cap.copy()
pairs = ['13','14','15','23','24','25','35','45']
J.add_edges_from((14+i,14+j) for i,j in combinations(range(8),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))
J.add_edges_from([(20,1),(21,9),(16,3),(19,8)])
rim = nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
base = cap.copy()
base.add_edges_from([(1,3),(8,9)])

six = nx.Graph()
ends = [[] for _ in range(6)]
for i,j,m in [(0,4,2),(1,3,2),(1,5,2),(2,4,2),(0,5,3),(2,3,3),(1,4,1)]:
    for k in range(m):
        ends[i].append((j,k))
        ends[j].append((i,k))
for row in ends:
    row.sort()
for i,order in enumerate("02413 03124 02314 01234 01234 01234".split()):
    nx.add_cycle(six,[5*i+int(k) for k in order])
    for t,(j,k) in enumerate(ends[i]):
        if i<j:
            six.add_edge(5*i+t,5*j+ends[j].index((i,k)))

hosts = {'J':J,'R':rim,'P':nx.petersen_graph(),'K':nx.complete_graph(4),
         'Q':base,'Pr':nx.circular_ladder_graph(3),'S':six}
assert all(nx.is_connected(g) and set(dict(g.degree()).values())=={3}
           for g in hosts.values())

arms = {}
for h in ('J','R'):
    g = hosts[h]
    for v in sorted(g):
        for root in sorted(g[v]):
            a,b = sorted(set(g[v])-{root})
            if g.has_edge(a,b):
                continue
            f = g.copy()
            f.remove_node(v)
            f.add_edge(a,b)
            if nx.is_connected(f) and nx.triangles(f,root):
                arms['del',h,v,root] = (f,root)

def cap_with_chain(chain):
    f = cap.copy()
    f.add_edges_from([(14,1),(14,8)])
    off,tail = 15,3
    for g,u,v in chain:
        h = g.copy()
        h.remove_edge(u,v)
        f.update(nx.relabel_nodes(h,{z:z+off for z in h}))
        f.add_edge(tail,off+u)
        tail = off+v
        off += max(h)+1
    f.add_edge(tail,9)
    return f,14

for name,g in hosts.items():
    for u,v in sorted(tuple(sorted(e)) for e in g.edges()):
        f = g.copy()
        f.remove_edge(u,v)
        if not nx.is_connected(f):
            continue
        a = max(f)+1
        nx.add_cycle(f,[a,a+1,a+2])
        f.add_edges_from([(u,a+1),(v,a+2)])
        arms['tri',name,u,v] = (f,a)
        for i,j in ((u,v),(v,u)):
            arms['cap',name,i,j] = cap_with_chain([(g,i,j)])
for k in (2,3,4,8):
    arms['diamonds',k] = cap_with_chain([(hosts['K'],0,1)]*k)

ids, tabs, rep, armid = {}, [], [], {}
for name,(g,r) in arms.items():
    t = table(g,r)
    if t not in ids:
        ids[t] = len(tabs)
        tabs.append(t)
        rep.append(name)
    armid[name] = ids[t]
print('construction counts', dict(Counter(k[0] for k in arms)))
for i,t in enumerate(tabs):
    print('table',i,'representative',rep[i],'multiplicity',list(armid.values()).count(i),
          'profiles',' '.join(''.join(map(str,p)) for p in t))

hub = list(product(range(4),repeat=3))
hub = [h for h in hub if len(set(h))==3]
assert len(hub)==24
def signature(t,i):
    ok = forced = 0
    for z,h in enumerate(hub):
        choices = [p for p in t if all(p[c]+1+(i!=j)>R[c] for j,c in enumerate(h))]
        if choices:
            ok |= 1<<z
            if all(p[3]==0 for p in choices):
                forced |= 1<<z
    return ok,forced
sig = [[signature(t,i) for i in range(3)] for t in tabs]
def mask(a):
    (o,f),(p,g),(q,h) = [sig[k][i] for i,k in enumerate(a)]
    return o & p & q & ~((f&g)|(g&h)|(h&f))

dist = Counter()
weighted = Counter()
mult = Counter(armid.values())
least = None
for a in product(range(len(tabs)),repeat=3):
    n = mask(a).bit_count()
    dist[n] += 1
    weighted[n] += mult[a[0]]*mult[a[1]]*mult[a[2]]
    if least is None or n<least[0]:
        least = n,a
starter = [('del','J',11,4),('del','J',11,4),('del','R',15,0)]
print('survivors -> ordered table triples',sorted(dist.items()))
print('survivors -> ordered construction triples',sorted(weighted.items()))
print('minimum',least,'representatives',[rep[k] for k in least[1]])

def intact_check(names):
    f = nx.cycle_graph(3)
    off = 3
    for i,name in enumerate(names):
        g,r = arms[name]
        ix = {v:off+j for j,v in enumerate(sorted(g))}
        f.update(nx.relabel_nodes(g,ix))
        f.add_edge(i,ix[r])
        off += len(g)
    assert nx.is_connected(f) and set(dict(f.degree()).values())=={3}
    x,cl = packing_cnf(f)
    result = 0
    witness = None
    with Solver(name='g3',bootstrap_with=cl) as s:
        for z,h in enumerate(hub):
            if s.solve(assumptions=[x[i,c] for i,c in enumerate(h)]):
                result |= 1<<z
                if witness is None:
                    m = set(s.get_model())
                    witness = [next(c for c in range(4) if x[v,c] in m) for v in sorted(f)]
    assert result==mask([armid[k] for k in names])
    mins = None
    if witness is not None:
        ds = dict(nx.all_pairs_shortest_path_length(f))
        mins = [min((ds[u][v] for u,v in combinations(sorted(f),2)
                     if witness[u]==witness[v]==c),default=float('inf')) for c in range(4)]
        assert all(d>r for d,r in zip(mins,R))
    print('intact',names,'vertices',len(f),'CNF clauses',len(cl),
          'hub survivors',result.bit_count(),'hub mask',hex(result),
          'colouring',None if witness is None else ''.join(map(str,witness)),'min distances',mins)

intact_check(starter)
intact_check([rep[k] for k in least[1]])
```
