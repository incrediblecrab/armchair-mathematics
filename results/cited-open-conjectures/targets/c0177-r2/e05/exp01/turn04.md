```python
import itertools as it, time, base64, zlib, struct
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

sharp = """13524 02345 01345 01425 01235 01234
12534 02345 04135 02415 01235 01234
12354 03425 01354 01245 01253 01234
13254 02435 01543 01524 01253 01234
13524 02345 01435 02415 01253 01234
13254 03425 01345 02514 01253 01234
13425 02354 01543 01452 01325 01234""".splitlines()
def oldbases():
    yield nx.petersen_graph()
    g = nx.cycle_graph(16)
    g.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
    yield g
    for line in sharp:
        rows = line.split()
        g = nx.Graph()
        for i,r in enumerate(rows):
            for j,a in enumerate(r):
                g.add_edge(5*i+j,5*i+(j+1)%5)
                g.add_edge(5*i+j,5*int(a)+rows[int(a)].index(str(i)))
        yield g

rad = (1,1,2,3)
P = [p for p in it.product(*(range(s+1) for s in rad)) if p.count(0)==1]
N = len(P)
swap = [P.index((p[1],p[0],p[2],p[3])) for p in P]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
C = tuple(sum(1<<j for j,q in enumerate(P)
              if all(d+1+e>s for d,e,s in zip(p,q,rad)))
          for p in P)
D = tuple(sum(1<<j for j,q in enumerate(P)
              if all(x<=y for x,y in zip(p,q))) for p in P)
def prod(a,b):
    memo = {0:0}
    def row(x):
        if x not in memo:
            t = x & -x
            memo[x] = b[t.bit_length()-1] | row(x-t)
        return memo[x]
    return tuple(row(x) for x in a)
def transpose(a):
    return tuple(sum(1<<i for i,r in enumerate(a) if r>>j&1) for j in range(N))
def le(a,b):
    return all(not (x & ~y) for x,y in zip(a,b))
def minima(ts):
    ans = []
    for t in sorted(set(ts),key=lambda t:(sum(r.bit_count() for r in t),t)):
        if not any(le(s,t) for s in ans):
            ans.append(t)
    return ans
def relation(g,u,v):
    dist = dict(nx.all_pairs_shortest_path_length(g))
    def x(i,c): return 4*i+c+1
    with Glucose3() as S:
        for i in g:
            S.add_clause([x(i,c) for c in range(4)])
            for a,b in it.combinations(range(4),2):
                S.add_clause([-x(i,a),-x(i,b)])
            for j,d in dist[i].items():
                if i<j:
                    for c,s in enumerate(rad):
                        if d<=s: S.add_clause([-x(i,c),-x(j,c)])
        ass = []
        last = 4*len(g)
        for port in (u,v):
            ball = {}
            for c,s in enumerate(rad):
                ball[c,0] = x(port,c)
                for k in range(1,s):
                    last += 1
                    near = [x(i,c) for i,d in dist[port].items() if d<=k]
                    S.add_clause([-last]+near)
                    for z in near: S.add_clause([-z,last])
                    ball[c,k] = last
            ass.append([[lit for c,d in enumerate(p) for lit in
                         (([-ball[c,d-1]] if d>0 else []) +
                          ([ball[c,d]] if d<rad[c] else []))]
                        for p in P])
        rr = [0]*N
        for i in range(N):
            for j in range(N):
                if (i,j)>(swap[i],swap[j]): continue
                if S.solve(assumptions=ass[0][i]+ass[1][j]):
                    rr[i] |= 1<<j
                    rr[swap[i]] |= 1<<swap[j]
        return tuple(rr)

print("profile numbering:",list(enumerate(P)))
start=time.monotonic()
rels={}
for k,g in enumerate(oldbases()):
    assert set(dict(g.degree()).values())=={3}
    for u,v in sorted(g.edges()):
        g.remove_edge(u,v)
        r=relation(g,u,v)
        rels.setdefault(r,(k,u,v))
        rels.setdefault(transpose(r),(k,v,u))
        g.add_edge(u,v)
    print("base, cumulative exact relations, seconds:",k,len(rels),round(time.monotonic()-start,1),flush=True)
for label,lower in [("exact",False),("lower_bound",True)]:
    dt=transpose(D)
    rr={}
    for r,rep in rels.items():
        rr.setdefault(prod(prod(D,r),dt) if lower else r,rep)
    ts={}
    for r,rep in rr.items():
        ts.setdefault(prod(r,C),rep)
    t2={prod(a,b) for a in ts for b in ts}
    t3={prod(a,b) for a in t2 for b in ts}
    p=P.index((0,1,1,2))
    minimal=minima(ts)
    print(label,"relations/transfers/minimal/pairs/triples/common p:",
          len(rr),len(ts),len(minimal),len(t2),len(t3),all(t[p]>>p&1 for t in t2|t3))
    print("minimal (rep, number of entries, rows as decimal masks):")
    for t in minimal:
        print(ts[t],sum(x.bit_count() for x in t),*t)
    blob=b''.join(struct.pack("<3B17I",*ts[t],*t) for t in sorted(ts))
    print(label,"all transfers B85",base64.b85encode(zlib.compress(blob,9)).decode())
```
