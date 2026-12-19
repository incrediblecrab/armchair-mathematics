```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
P = [p for p in product(*(range(r+1) for r in R)) if p.count(0)==1]
idx = {p:i for i,p in enumerate(P)}
N = len(P)

cap = nx.Graph()
for row in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(cap,row)
cap.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
J = cap.copy()
pairs = ['13','14','15','23','24','25','35','45']
J.add_edges_from((14+i,14+j) for i,j in combinations(range(8),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))
J.add_edges_from([(20,1),(21,9),(16,3),(19,8)])
Q = cap.copy()
Q.add_edges_from([(1,3),(8,9)])
rim = nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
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
hosts = dict(J=J,R=rim,Q=Q,S=six,P=nx.petersen_graph(),K=nx.complete_graph(4),
             Pr=nx.circular_ladder_graph(3))
cap.add_edges_from([(14,1),(14,8)])
caps = {'triangle':(nx.cycle_graph(3),0,1,2),'sharp':(cap,14,3,9)}

def joint(g,ports):
    vs = sorted(g)
    x = {(v,c):4*i+c+1 for i,v in enumerate(vs) for c in range(4)}
    cl = []
    for v in vs:
        cl.append([x[v,c] for c in range(4)])
        cl.extend([-x[v,c],-x[v,k]] for c,k in combinations(range(4),2))
        for w,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w>v:
                cl.extend([-x[v,c],-x[w,c]] for c,r in enumerate(R) if d<=r)
    av = 4*len(vs)
    requests = []
    for port in ports:
        ds = nx.single_source_shortest_path_length(g,port,cutoff=3)
        shell = {}
        for c,r in enumerate(R):
            for d in range(r):
                av += 1
                shell[c,d] = av
                cl.append([-av]+[x[v,c] for v in vs if ds.get(v,4)==d])
        requests.append([[-x[v,c] for v in vs for c,k in enumerate(p) if ds.get(v,4)<k]
                         +[shell[c,k] for c,k in enumerate(p) if k<R[c]] for p in P])
    with Solver(name='g3', bootstrap_with=cl) as s:
        def visit(j,path,ass):
            if j==len(ports):
                yield path
            else:
                for a,req in enumerate(requests[j]):
                    aa = ass+req
                    if s.solve(assumptions=aa):
                        yield from visit(j+1,path+(a,),aa)
        return list(visit(0,(),[]))

def mat(pairs):
    a = [0]*N
    for i,j in pairs:
        a[i] |= 1<<j
    return tuple(a)

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits -= b

C = mat((i,j) for i,p in enumerate(P) for j,q in enumerate(P)
        if all(a+1+b>r for a,b,r in zip(p,q,R)))

@lru_cache(None)
def image(bits,m):
    out = 0
    for i in indices(bits):
        out |= m[i]
    return out

def compose(a,b):
    return tuple(image(bits,b) for bits in a)

gen, oriented = {}, Counter()
for h,g in hosts.items():
    for u,v in sorted(tuple(sorted(e)) for e in g.edges()):
        f = g.copy()
        f.remove_edge(u,v)
        br = int(not nx.is_connected(f))
        t = joint(f,[u,v])
        gen.setdefault((br,mat(t)),(h,u,v))
        gen.setdefault((br,mat((j,i) for i,j in t)),(h,v,u))
        oriented[br] += 2
right = {}
for (br,m),name in gen.items():
    right.setdefault((br,compose(C,m)),name)
print('oriented, matrices, right extensions by #opened bridges',
      sorted(oriented.items()),sorted(Counter(b for b,_ in gen).items()),
      sorted(Counter(b for b,_ in right).items()),flush=True)

# The closed arm is connected exactly when at most one block is an opened bridge.
# Nonadjacent ports in every block protect end profiles during concatenation.
seen = {key:(name,) for key,name in gen.items()}
front = list(seen)
layers,checks = [],Counter()
while front:
    layers.append(tuple(sum(b==i for b,_ in front) for i in (0,1)))
    nxt = []
    for key in front:
        b,m = key
        for (c,r),name in right.items():
            if b+c<=1:
                checks[b+c] += 1
                n = b+c,compose(m,r)
                if n not in seen:
                    seen[n] = seen[key]+(name,)
                    nxt.append(n)
    front = nxt
print('shortest-length layers (no bridge,one bridge)',layers,
      'total states',len(seen),'eligible extensions',dict(checks),flush=True)

def build(kind,chain):
    base,root,left,rightport = caps[kind]
    f = base.copy()
    tail = left
    for h,u,v in chain:
        g = hosts[h].copy()
        g.remove_edge(u,v)
        off = max(f)+1
        f.update(nx.relabel_nodes(g,lambda z:z+off))
        f.add_edge(tail,off+u)
        tail = off+v
    f.add_edge(tail,rightport)
    assert nx.is_connected(f) and all(d==3-(v==root) for v,d in f.degree())
    return f,root

alltables = set()
for kind,(base,root,l,r) in caps.items():
    assert base.has_edge(l,r)
    dl,dr = (nx.shortest_path_length(base,root,v) for v in (l,r))
    close = [[0]*N for _ in P]
    for k,a,b in joint(base,[root,l,r]):
        for i in indices(C[a]):
            for j in indices(C[b]):
                if P[i][3]==P[j][3]==0:
                    continue
                # Both seams can bring a B within distance 2 of the triangle
                # root. The root profile must be that in the completed arm.
                z = idx[tuple(min(P[k][c],dl+1+P[i][c],dr+1+P[j][c])
                              for c in range(4))]
                close[z][i] |= 1<<j
    hist,examples = Counter(),{}
    for (br,m),chain in seen.items():
        t = sum(1<<z for z,rows in enumerate(close) if any(x&y for x,y in zip(m,rows)))
        hist[br,t] += 1
        examples.setdefault((br,t),chain)
        alltables.add(t)
    for (br,t),n in sorted(hist.items()):
        chain = examples[br,t]
        f,v = build(kind,chain)
        actual = sum(1<<k for k, in joint(f,[v]))
        assert actual==t
        print(kind,'bridges',br,'root table',hex(t),'matrices',n,
              'shortest representative',chain,'intact vertices',len(f))

seed = {0x1738e,0x1f3cf,0x1b3cf,0x1e38e,0x1638e,0x1e186,0x1d34d,0x18104,
        0x730c,0x1530c,0x1728a}
ts = sorted(alltables|seed)
H = [h for h in product(range(4),repeat=3) if len(set(h))==3]
def sig(t,i):
    o = f = 0
    for z,h in enumerate(H):
        choices = [P[k] for k in indices(t) if all(P[k][c]+1+(j!=i)>R[c] for j,c in enumerate(h))]
        if choices:
            o |= 1<<z
            if all(p[3]==0 for p in choices):
                f |= 1<<z
    return o,f
sigs = [[sig(t,i) for t in ts] for i in range(3)]
hist = Counter()
for (a,x),(b,y),(c,z) in product(*sigs):
    hist[a&b&c&~((x&y)|(y&z)|(z&x))] += 1
print('mixed with prior tables',len(ts),'hub mask, survivors, ordered triples',
      [(hex(m),m.bit_count(),n) for m,n in hist.items()])
```
