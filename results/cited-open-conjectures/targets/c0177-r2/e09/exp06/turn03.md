```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
P = [p for p in product(*(range(r+1) for r in R)) if p.count(0)==1]
N = len(P)
assert N==17

cap = nx.Graph()
for row in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(cap,row)
cap.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
J = cap.copy()
pairs = ['13','14','15','23','24','25','35','45']
J.add_edges_from((14+i,14+j) for i,j in combinations(range(8),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))
J.add_edges_from([(20,1),(21,9),(16,3),(19,8)])
rim = nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
Q = cap.copy()
Q.add_edges_from([(1,3),(8,9)])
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
         'Q':Q,'Pr':nx.circular_ladder_graph(3),'S':six}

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
        ds = nx.single_source_shortest_path_length(g,port)
        shell = {}
        for c,r in enumerate(R):
            for d in range(r):
                av += 1
                shell[c,d] = av
                cl.append([-av]+[x[v,c] for v in vs if ds[v]==d])
        requests.append([[-x[v,c] for v in vs for c,k in enumerate(p) if ds[v]<k]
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

C = mat((i,j) for i,p in enumerate(P) for j,q in enumerate(P)
        if all(a+1+b>r for a,b,r in zip(p,q,R)))

def indices(bits):
    while bits:
        lsb = bits & -bits
        yield lsb.bit_length()-1
        bits -= lsb

gen = {}
orient = 0
for h,g in hosts.items():
    for u,v in sorted(tuple(sorted(e)) for e in g.edges()):
        f = g.copy()
        f.remove_edge(u,v)
        if not nx.is_connected(f):
            continue
        assert not f.has_edge(u,v)
        t = joint(f,[u,v])
        gen.setdefault(mat(t),(h,u,v))
        gen.setdefault(mat((j,i) for i,j in t),(h,v,u))
        orient += 2
print('oriented blocks',orient,'distinct exact two-port matrices',len(gen),flush=True)

# A path of length <=3 using two seams must use a single edge between
# the intermediate block's ports. Opened edges never leave adjacent ports.
@lru_cache(None)
def image(bits,m):
    out = 0
    for i in indices(bits):
        out |= m[i]
    return out

def compose(a,b):
    return tuple(image(bits,b) for bits in a)

right = {}
for g,name in gen.items():
    right.setdefault(compose(C,g),name)
print('distinct right extensions',len(right),flush=True)

# The sharp cap DOES have adjacent ports. Forbid a B on both outside
# endpoints of its two seams, even for a single opened block.
cap.add_edges_from([(14,1),(14,8)])
assert cap.has_edge(3,9)
local = joint(cap,[14,3,9])
close = [[0]*N for _ in P]
rootB = sum(1<<j for j,q in enumerate(P) if q[3]==0)
for k,a,b in local:
    for p in indices(C[a]):
        close[k][p] |= C[b] & (~rootB if P[p][3]==0 else -1)

def root_table(m):
    return tuple(P[k] for k,rows in enumerate(close) if any(x&y for x,y in zip(m,rows)))

seen = {m:(name,) for m,name in gen.items()}
front = list(seen)
rootrep = {}
counts = Counter()
layers = []
while front:
    layers.append(len(front))
    nxt = []
    for m in front:
        t = root_table(m)
        counts[t] += 1
        rootrep.setdefault(t,seen[m])
        for r,name in right.items():
            n = compose(m,r)
            if n not in seen:
                seen[n] = seen[m]+(name,)
                nxt.append(n)
    front = nxt
print('shortest length layers',layers,'total matrices',len(seen),
      'right extensions checked',len(seen)*len(right),'cap joint triplets',len(local))
for t,names in rootrep.items():
    print('cap root table',counts[t],'matrices; shortest example',names,
          'profiles',' '.join(''.join(map(str,p)) for p in t))

# Include the exact single-arm tables measured on turn 1.
rows = [
'0112 0113 0121 1012 1013 1021 1101 1102 1103 1120',
'0111 0112 0113 0121 1011 1012 1013 1021 1101 1102 1103 1110 1120',
'0111 0112 0113 0121 1011 1012 1013 1021 1101 1102 1110 1120',
'0112 0113 0121 1012 1013 1021 1102 1103 1110 1120',
'0112 0113 0121 1012 1013 1021 1102 1103 1120',
'0112 0113 1012 1013 1102 1103 1110 1120',
'0111 0113 0121 1011 1013 1021 1101 1103 1110 1120',
'0113 1013 1110 1120',
'0113 0121 1013 1021 1101 1102 1103']
ts = sorted(set(tuple(tuple(map(int,p)) for p in row.split()) for row in rows)|set(rootrep))
hub = [h for h in product(range(4),repeat=3) if len(set(h))==3]
def sig(t,i):
    o = f = 0
    for z,h in enumerate(hub):
        choices = [p for p in t if all(p[c]+1+(j!=i)>R[c] for j,c in enumerate(h))]
        if choices:
            o |= 1<<z
            if all(p[3]==0 for p in choices):
                f |= 1<<z
    return o,f
sigs = [[sig(t,i) for t in ts] for i in range(3)]
hist = Counter()
for (a,x),(b,y),(c,z) in product(*sigs):
    hist[a&b&c&~((x&y)|(y&z)|(z&x))] += 1
print('all finite chains mixed with turn 1:',len(ts),'root tables; hub mask counts',
      [(hex(m),m.bit_count(),n) for m,n in hist.items()])
print('survivor masks decoded',
      {hex(m):[''.join(map(str,h)) for i,h in enumerate(hub) if m>>i&1] for m in hist})
```
