```python
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
P = list(p for p in product(*(range(r+1) for r in R)) if p.count(0)==1)
pi = {p:i for i,p in enumerate(P)}
H = [h for h in product(range(4),repeat=3) if len(set(h))==3]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def cnf(g):
    vs = sorted(g)
    x = {(v,c):4*i+c+1 for i,v in enumerate(vs) for c in range(4)}
    cl = []
    for v in vs:
        cl.append([x[v,c] for c in range(4)])
        cl.extend([-x[v,c],-x[v,k]] for c,k in combinations(range(4),2))
        for w,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w>v:
                cl.extend([-x[v,c],-x[w,c]] for c,r in enumerate(R) if d<=r)
    return x,cl

def exact_table(g,v):
    assert nx.is_connected(g) and all(d==3-(k==v) for k,d in g.degree())
    x,cl = cnf(g)
    ds = nx.single_source_shortest_path_length(g,v)
    shell = {}
    for c,r in enumerate(R):
        for k in range(r):
            y = 4*len(g)+1+len(shell)
            shell[c,k] = y
            cl.append([-y]+[x[w,c] for w in g if ds[w]==k])
    m = 0
    with Solver(name='g3',bootstrap_with=cl) as s:
        for i,p in enumerate(P):
            a = [-x[w,c] for w in g for c,k in enumerate(p) if ds[w]<k]
            a.extend(shell[c,k] for c,k in enumerate(p) if k<R[c])
            if s.solve(assumptions=a):
                m |= 1<<i
    return m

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
hosts = dict(J=J,R=rim,Q=Q,P=nx.petersen_graph(),K=nx.complete_graph(4))

def del_arm(g,v,r):
    a,b = sorted(set(g[v])-{r})
    f = g.copy()
    f.remove_node(v)
    f.add_edge(a,b)
    return f,r

def tri_arm(g,u,v):
    f = g.copy()
    f.remove_edge(u,v)
    w = max(f)+1
    nx.add_cycle(f,[w,w+1,w+2])
    f.add_edges_from([(u,w+1),(v,w+2)])
    return f,w

leaves = {}
for h,v,r in [('J',11,4),('R',0,1),('R',15,0)]:
    leaves[f'del:{h}:{v}:{r}'] = del_arm(hosts[h],v,r)
for h,u,v in [('J',4,11),('J',6,7),('J',6,13),('J',14,18),('P',0,1),('K',0,1)]:
    leaves[f'tri:{h}:{u}:{v}'] = tri_arm(hosts[h],u,v)

# An opened bridge is disconnected, but capping BOTH ends reconnects it.
# The other hosts in turn 1 (prism and six-pentagon expansion) are bridgeless.
for h,g in hosts.items():
    for u,v in nx.bridges(g):
        leaves[f'tri:{h}:{u}:{v}'] = tri_arm(g,u,v)
        for l,r in [(u,v),(v,u)]:
            f = cap.copy()
            f.add_edges_from([(14,1),(14,8)])
            block = g.copy()
            block.remove_edge(l,r)
            f.update(nx.relabel_nodes(block,lambda z:z+15))
            f.add_edges_from([(3,15+l),(9,15+r)])
            leaves[f'cap:{h}:{l}:{r}'] = f,14

best,recipe = {},{}
for name,(g,r) in leaves.items():
    t = exact_table(g,r)
    if t not in best or len(g)<best[t]:
        best[t],recipe[t] = len(g),name
    print('seed',name,hex(t))

# Joining two rooted arms by a bridge makes a cubic host. Open that very
# bridge and cap its ends by a fresh triangle. Close this same cap operation
# under arbitrary finite iteration; positions 1 and 2 carry the two children.
ok = [[[all(p[c]+1+(j!=i)>R[c] for j,c in enumerate(h))
        for p in P] for i in range(3)] for h in H]
local = [[0]*len(P) for _ in P]
for a,p in enumerate(P):
    for b,q in enumerate(P):
        if p[3]==q[3]==0:
            continue
        for z,h in enumerate(H):
            if ok[z][1][a] and ok[z][2][b]:
                new = tuple(min([r,2+p[c],2+q[c]]+[int(j!=0) for j,d in enumerate(h) if d==c])
                            for c,r in enumerate(R))
                local[a][b] |= 1<<pi[new]
assert all(local[i][j]==local[j][i] for i in range(len(P)) for j in range(len(P)))

def combine(a,b):
    out = 0
    for i in bits(a):
        for j in bits(b):
            out |= local[i][j]
    return out

ops = {}
while True:
    changed = False
    for a,b in combinations_with_replacement(sorted(best),2):
        if (a,b) not in ops:
            ops[a,b] = combine(a,b)
        c = ops[a,b]
        w = best[a]+best[b]+3
        if w<best.get(c,float('inf')):
            best[c],recipe[c] = w,(a,b)
            changed = True
    if not changed:
        break
print('closure tables',len(best),'unordered cap operations checked',len(ops))
for t in sorted(best,key=lambda t:(best[t],t)):
    name = recipe[t]
    print(hex(t),best[t],name if isinstance(name,str) else tuple(map(hex,name)),
          ' '.join(''.join(map(str,P[i])) for i in bits(t)))

def attach(children,positions):
    f = nx.cycle_graph(3)
    for (g,r),j in zip(children,positions):
        ix = {v:len(f)+k for k,v in enumerate(sorted(g))}
        f.update(nx.relabel_nodes(g,ix))
        f.add_edge(j,ix[r])
    return f

def build(t):
    rec = recipe[t]
    if isinstance(rec,str):
        return leaves[rec]
    return attach([build(k) for k in rec],(1,2)),0

def sig(t,i):
    o = f = 0
    for z in range(len(H)):
        choices = [j for j in bits(t) if ok[z][i][j]]
        if choices:
            o |= 1<<z
            if all(P[j][3]==0 for j in choices):
                f |= 1<<z
    return o,f
S = {t:[sig(t,i) for i in range(3)] for t in best}
def mask(ts):
    (o,f),(p,g),(q,h) = [S[t][i] for i,t in enumerate(ts)]
    return o&p&q&~((f&g)|(g&h)|(h&f))

hist = Counter()
least = None
common = (1<<24)-1
for ts in combinations_with_replacement(sorted(best),3):
    variants = set(permutations(ts))
    m = mask(ts)
    n = m.bit_count()
    hist[n] += len(variants)
    for order in variants:
        common &= mask(order)
    key = n,3+sum(best[t] for t in ts),ts
    if least is None or key<least:
        least = key
assert sum(hist.values())==len(best)**3
print('survivors -> ordered triples',sorted(hist.items()),'common labels',common.bit_count())
n,size,ts = least
print('smallest minimizer',n,size,tuple(map(hex,ts)),[h for z,h in enumerate(H) if mask(ts)>>z&1])

for t in set(ts):
    g,r = build(t)
    assert exact_table(g,r)==t
g = attach([build(t) for t in ts],range(3))
assert nx.is_connected(g) and set(dict(g.degree()).values())=={3} and len(g)==size
x,cl = cnf(g)
observed = 0
witness = None
with Solver(name='g3',bootstrap_with=cl) as s:
    unrestricted = s.solve()
    for z,h in enumerate(H):
        if s.solve(assumptions=[x[i,c] for i,c in enumerate(h)]):
            observed |= 1<<z
            if witness is None:
                model = set(s.get_model())
                witness = [next(c for c in range(4) if x[v,c] in model) for v in range(len(g))]
assert unrestricted==bool(observed) and observed==mask(ts)
print('intact unrestricted SAT',unrestricted,'hub mask',hex(observed),'CNF clauses',len(cl))
if witness is None:
    print('counterexample edges',sorted(tuple(sorted(e)) for e in g.edges()))
else:
    ds = dict(nx.all_pairs_shortest_path_length(g))
    mins = [min((ds[v][w] for v,w in combinations(range(len(g)),2) if witness[v]==witness[w]==c),
                default=float('inf')) for c in range(4)]
    assert all(v>r for v,r in zip(mins,R))
    print('colouring',''.join(map(str,witness)),'class minima',mins)
```
