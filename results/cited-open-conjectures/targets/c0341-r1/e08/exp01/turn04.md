```python
import itertools as it
import hashlib, time
from collections import Counter
import networkx as nx
import numpy as np

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def eid(u,v): return ix[tuple(sorted((u,v)))]
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b
def mask(t): return sum(1 << i for i in t)
P = [mask(t) for t in it.combinations(range(5), 2)]
K = np.array([[int(not (a & b)) for b in P] for a in P], dtype=np.int64)
walk = [np.linalg.matrix_power(K, n) > 0 for n in range(7)]
allowed = {}
for x in (2,4,6):
    R = walk[x] & walk[7-x]
    ts = sorted({(P[i] & P[j]).bit_count() for i,j in zip(*np.where(R))})
    assert all(R[i,j] == ((P[i]&P[j]).bit_count() in ts) for i,j in it.product(range(10),repeat=2))
    allowed[x] = ts
print("exact endpoint overlap tables from Petersen adjacency powers:", allowed, flush=True)

perms = sorted({tuple(eid(g[u],g[v]) for u,v in E)
                for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
identity = perms.index(tuple(range(30)))
cy = {3:set(),4:set(),5:set()}
def dfs(p):
    if len(p)>=3 and p[1]<p[-1] and G.has_edge(p[-1],p[0]):
        cy[len(p)].add(mask(eid(u,v) for u,v in zip(p,p[1:]+p[:1])))
    if len(p)<5:
        for v in G[p[-1]]:
            if v>p[0] and v not in p: dfs(p+[v])
for u in G: dfs([u])
tri,quad = sorted(cy[3]),sorted(cy[4])
forbid = [[m for m in cy[3]|cy[5] if m>>i&1] for i in range(30)]
lut = np.zeros((120,3,1024),dtype=np.uint32)
for h,p in enumerate(perms):
    for j in range(3):
        for i in range(10):
            n = 1<<i
            lut[h,j,n:2*n] = lut[h,j,:n] | (1<<p[10*j+i])
def image(h,v): return lut[h,0,v&1023] | lut[h,1,(v>>10)&1023] | lut[h,2,v>>20]
hs = [h for h in range(120) if h!=identity]
levels = [np.array([0],np.uint32)]
while True:
    chunks = []
    for i in range(30):
        old = levels[-1]
        v = old[(old&((2<<i)-1))==0] | (1<<i)
        for m in forbid[i]: v = v[(v&m)!=m]
        for h in hs:
            if not len(v): break
            v = v[image(h,v)<=v]
        if len(v): chunks.append(v)
    if not chunks: break
    levels.append(np.sort(np.concatenate(chunks)))
flat = np.concatenate(levels)
assert hashlib.sha256(flat.astype("<u4").tobytes()).hexdigest() == "3ec4194785350451a9f3a81e9c313c227ebc5bc4bc5cde2d88048a2496d83bdc"

# With the unit mask fixed, the only non-unary restrictions on the
# remaining variables forbid pairs of x=2 edges on single-unit triangles.
FULL = (1<<30)-1
def residual(U):
    A=D=0; pairs=[]
    for t in tri:
        w=t & ~U
        k=w.bit_count()
        if k==1: A |= w
        elif k==2: pairs.append(w)
        else: assert k==3
    for t in quad:
        w=t & ~U
        if w.bit_count()==1: D |= w
    for w in pairs:
        if w&A:
            assert (w&A).bit_count()==1
            D |= w&~A
    assert not (A&D)
    F=FULL & ~(U|A|D)
    return F,[w for w in pairs if w&F==w]

fib=[0,1]
for _ in range(32): fib.append(sum(fib[-2:]))
def count_free(F, pairs):
    # Each flexible edge belongs to at most two conflicting triangle pairs.
    adj={}
    for w in pairs:
        u=w&-w; v=w^u
        assert v and not v&(v-1)
        adj[u]=adj.get(u,0)|v
        adj[v]=adj.get(v,0)|u
    active=sum(adj)
    count=1<<(F&~active).bit_count()
    while active:
        frontier=active&-active; component=0; path=False
        while frontier:
            u=frontier&-frontier
            component |= u
            d=adj[u].bit_count()
            assert 1<=d<=2
            path |= d==1
            frontier=(frontier | adj[u]) & ~component
        active &= ~component
        n=component.bit_count()
        count *= fib[n+2] if path else fib[n-1]+fib[n+1]
    return count

# Also count distinct full assignments modulo symmetry by Burnside on
# each unit-mask stabilizer. Fixed x=2 sets are unions of permutation cycles.
orbit_data={}
for h in hs:
    groups=[]; representative={}; todo=FULL
    while todo:
        b=todo&-todo; i=b.bit_length()-1; om=0
        while not (om>>i&1):
            om |= 1<<i
            representative[1<<i]=b
            i=perms[h][i]
        groups.append((om,b))
        todo &= ~om
    orbit_data[h]=groups,representative
def fixed_count(h,F,pairs):
    groups,rep=orbit_data[h]
    Q=0
    for om,b in groups:
        if om&F:
            assert om&F==om
            Q|=b
    edges=set()
    for w in pairs:
        u=w&-w; a,b=rep[u],rep[w^u]
        if a==b: Q&=~a
        else: edges.add(a|b)
    return count_free(Q,[w for w in edges if w&Q==w])

labeled=orbits=labeled_units=0
for k,vs in enumerate(levels):
    extra={}
    for h in hs:
        for j in np.flatnonzero(image(h,vs)==vs):
            extra.setdefault(int(j),[]).append(h)
    lk=ok=uk=0
    for j,v in enumerate(vs):
        F,pairs=residual(int(v))
        n=count_free(F,pairs)
        stab=extra.get(j,())
        s=1+len(stab)
        assert 120%s==0
        total=n+sum(fixed_count(h,F,pairs) for h in stab)
        assert total%s==0
        lk+=n*(120//s); ok+=total//s; uk+=120//s
    labeled+=lk; orbits+=ok; labeled_units+=uk
    print("unit edges",k,"labeled eligible assignments",lk,"assignment orbits",ok,flush=True)
print("TOTAL labeled unit masks",labeled_units,"labeled eligible assignments",labeled,
      "full assignment orbits",orbits,"out of",3**30,"labeled assignments",
      "seconds",round(time.monotonic()-start,2),flush=True)
```
