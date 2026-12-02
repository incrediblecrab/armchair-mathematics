```python
from collections import defaultdict, Counter
from functools import lru_cache, reduce
from itertools import product
from operator import or_
import networkx as nx

LIMIT = 36
O = 64
bit0 = 1 << O
colors = (0, 1)  # white, black
states = list(product(colors, repeat=4))

def ix(a, b, x, y):
    return 8*a + 4*b + 2*x + y

def union(rows):
    return reduce(or_, rows, 0)

def values(row):
    return tuple(2*(i-O) for i in range(row.bit_length()) if (row >> i) & 1)

# A row encodes D/2, not the number of black vertices. Identical rows
# at different orders consequently have the same meaning.
@lru_cache(maxsize=65536)
def add(u, v):
    if not u or not v:
        return 0
    z = 0
    while u:
        b = u & -u
        z |= v << (b.bit_length()-1)
        u ^= b
    assert not (z & ((1 << O)-1))
    return z >> O

sr, pr = [], []
for a, d, x, y in states:
    sr.append([(ix(a,b,x,c), ix(c,d,b,y)) for b,c in product(colors,repeat=2)])
    pr.append([(ix(b,c,a,d), ix(e,f,a,d))
               for b,c,e,f in product(colors,repeat=4)
               if (a==x)+(a==b)+(a==e) <= 1 and (d==y)+(d==c)+(d==f) <= 1])

def compose(t, u, op):
    if op == 'S':
        return tuple(union(add(t[i],u[j]) for i,j in pairs) for pairs in sr)
    ans = []
    for (a,d,_,_), pairs in zip(states,pr):
        z = union(add(t[i],u[j]) for i,j in pairs)
        delta = a+d-1
        ans.append(z << delta if delta >= 0 else z >> -delta)
    return tuple(ans)

# Types: 0 = coincident, 1 = distinct adjacent, 2 = distinct nonadjacent.
def outtype(h, k, op):
    return 1 if op == 'S' and h == k == 0 else 2

def cap(t):
    return tuple(union(t[ix(a,b,1,1)] for a,b in product(colors,repeat=2)
                       if a+b == load) for load in (0,1))

def direct(t):
    return union(t[ix(a,b,b,a)] for a,b in product(colors,repeat=2))

def legals(g):
    n = len(g)
    assert set(g) == set(range(n))
    nb = [sum(1 << w for w in g[v]) for v in range(n)]
    full = (1 << n)-1
    for m in range(1 << n):
        w = full ^ m
        if all((s & (m if (m >> v) & 1 else w)).bit_count() <= 1
               for v,s in enumerate(nb)):
            yield m

def raw(g, l, r):
    n = len(g)
    assert all(g.degree(v) + (v==l) + (v==r) == 3 for v in g)
    ans = [0]*16
    for m in legals(g):
        a,b = (m>>l)&1, (m>>r)&1
        il = sum(((m>>v)&1)==a for v in g[l])
        ir = sum(((m>>v)&1)==b for v in g[r])
        z = 1 << (O + m.bit_count()-n//2)
        for x,y in product(colors,repeat=2):
            if l == r:
                ok = il+(x==a)+(y==a) <= 1
            else:
                ok = il+(x==a) <= 1 and ir+(y==b) <= 1
            if ok:
                ans[ix(a,b,x,y)] |= z
    return tuple(ans)

def reversed_table(t):
    return tuple(t[ix(b,a,y,x)] for a,b,x,y in states)

def concrete(p,q,op):
    g,l,r = p
    h,i,j = q
    off = len(g)
    k = nx.compose(g,nx.relabel_nodes(h,lambda v:v+off))
    i,j = i+off,j+off
    if op == 'S':
        k.add_edge(r,i)
        return k,l,j
    u = len(k)
    k.add_edges_from([(u,l),(u,i),(u+1,r),(u+1,j)])
    return k,u,u+1

def subedge(g,a,b):
    g = g.copy()
    p = len(g)
    g.remove_edge(a,b)
    g.add_edges_from([(a,p),(b,p)])
    return g

A = subedge(nx.complete_bipartite_graph(3,3),0,3)
B = nx.disjoint_union(A,A)
B.add_edges_from([(14,6),(14,13)])
seeds = defaultdict(list)
decor = {}
for name,branch in [('A',A),('B',B)]:
    g = branch.copy()
    v = len(g)
    g.add_edge(v,v-1)
    t = raw(g,v,v)
    decor[name] = (g,v,v),t
    seeds[len(g)].append((0,t,name))

# All cycle-plus-perfect-matching seeds through ten vertices, with
# duplicate isomorphism classes removed; explicitly add two non-Hamiltonian seeds.
graphs = defaultdict(list)
def keep(g):
    if not any(nx.is_isomorphic(g,h) for h in graphs[len(g)]):
        graphs[len(g)].append(g)

def matchings(g, vs):
    if not vs:
        yield []
        return
    a = vs[0]
    for j,b in enumerate(vs[1:],1):
        if not g.has_edge(a,b):
            for rest in matchings(g, vs[1:j]+vs[j+1:]):
                yield [(a,b)]+rest

for n in (4,6,8,10):
    cycle = nx.cycle_graph(n)
    for es in matchings(cycle,list(range(n))):
        g = cycle.copy()
        g.add_edges_from(es)
        keep(g)
keep(nx.petersen_graph())
g5 = subedge(nx.complete_graph(4),0,1)
g10 = nx.disjoint_union(g5,g5)
g10.add_edge(4,9)
keep(g10)
print("cubic seed graphs by order:", {n:len(v) for n,v in graphs.items()}, flush=True)

for n,group in graphs.items():
    for g in group:
        code = nx.to_graph6_bytes(g,header=False).strip().decode()
        assert set(nx.from_graph6_bytes(code.encode()).edges()) == set(
            (min(a,b),max(a,b)) for a,b in g.edges())
        for a,b in g.edges():
            h = g.copy()
            h.remove_edge(a,b)
            t = raw(h,a,b)
            for i,j,u in [(a,b,t),(b,a,reversed_table(t))]:
                seeds[n].append((2,u,('cut',code,i,j)))

# Independent labeled-graph checks, including coincident, adjacent,
# and nonadjacent terminals and both composition operations.
k4 = nx.complete_graph(4)
k4.remove_edge(0,1)
kp = (k4,0,1),raw(k4,0,1)
for p,t in [kp,decor['A']]:
    for q,u in [kp,decor['A']]:
        for op in ('S','P'):
            piece = concrete(p,q,op)
            assert raw(*piece) == compose(t,u,op)

p,t = decor['A']
g,l,r = concrete(p,p,'P')
v = len(g)
g.add_edges_from([(v,l),(v,r)])
actual = [set(),set()]
for m in legals(g):
    if (m>>v)&1:
        load = ((m>>l)&1)+((m>>r)&1)
        actual[load].add(2*m.bit_count()-len(g))
dp = tuple({1+d for d in values(z)} for z in cap(compose(t,t,'P')))
assert tuple(actual) == dp == ({-1},set())
print("19-vertex theta black-root rows, brute force = DP:", dp, flush=True)

byorder = defaultdict(list)
rep = {}
def install(n,h,t,expr):
    key = (h,t)
    if key not in rep:
        rep[key] = expr
        byorder[n].append(key)

total = Counter()
first = {}
for n in range(4,LIMIT+1,2):
    for h,t,e in seeds[n]:
        install(n,h,t,e)
    for op in ('S','P'):
        m = n - 2*(op=='P')
        for i in range(4,m-3,2):
            j = m-i
            if op=='P' and i>j:
                continue
            for ai,(h,t) in enumerate(byorder[i]):
                for bi,(k,u) in enumerate(byorder[j]):
                    if op=='P' and i==j and ai>bi:
                        continue
                    typ = outtype(h,k,op)
                    tab = compose(t,u,op)
                    if (typ,tab) not in rep:
                        install(n,typ,tab,(op,rep[h,t],rep[k,u]))
    c = Counter()
    for h,t in byorder[n]:
        if h != 0:
            z,o = cap(t)
            M,F = bool((z|o)&bit0),bool(z&(bit0>>1))
            cat = ('both' if M and F else 'M' if M else 'F' if F else 'neither')
            c[cat] += 1
            first.setdefault(cat,(n,rep[h,t],tuple(tuple(1+d for d in values(row))
                                                    for row in (z,o))))
        if h == 2:
            z = direct(t)
            assert set(values(z)) == {-d for d in values(z)}
            cat = 'direct0' if z&bit0 else 'direct2only' if z&(bit0<<1) else 'directBAD'
            c[cat] += 1
            first.setdefault(cat,(n,rep[h,t],values(z)))
    total.update(c)
    print("order",n,"new exact signatures",len(byorder[n]),dict(c),flush=True)

print("TOTAL",len(rep),dict(total),flush=True)
for k in ('F','neither','direct2only','directBAD'):
    if k in first:
        print("first",k,first[k],flush=True)

# Stronger test of the same hypothesis: can the finite search certify
# all further nesting by rowwise containment, without truncating D?
def subset(t,u):
    return all((a&b)==a for a,b in zip(t,u))

basis = defaultdict(list)
for h,t in sorted(rep,key=lambda p:sum(z.bit_count() for z in p[1])):
    if not any(subset(v,t) for v in basis[h]):
        basis[h].append(t)
print("minimal exact signatures by type:",{h:len(v) for h,v in basis.items()},flush=True)
basiskeys = [(h,t) for h in sorted(basis) for t in basis[h]]
miss = Counter()
for op in ('S','P'):
    for h,t in basiskeys:
        for k,u in basiskeys:
            b = compose(t,u,op)
            typ = outtype(h,k,op)
            if not any(subset(v,b) for v in basis[typ]):
                miss[op] += 1
print("ordered basis pairs per operation:",len(basiskeys)**2,
      "compositions containing no basis table of output type:",dict(miss),flush=True)
if len(basiskeys) <= 50:
    for h,t in basiskeys:
        print("basis",h,repr(rep[h,t]),"black-left rows",tuple(values(z) for z in t[8:]))
```
