```python
import itertools as it
import time
from collections import Counter, defaultdict
from functools import cache, lru_cache
import networkx as nx
import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

# Rings of arbitrary two-vertex identifications. Neither pair need be
# cofacial; incoming and outgoing pairs may intersect or coincide.
# Keep short-walk geometry together with the actual maximum-set relation.
start = time.monotonic()
pairs = list(it.combinations(range(4), 2))
blocks = []
seen = defaultdict(list)

def maxima(g):
    adj = [sum(1 << v for v in g[i]) for i in range(len(g))]
    @cache
    def a(s):
        if not s:
            return 0
        b = s & -s
        r = s ^ b
        return max(a(r), 1 + a(r & ~adj[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m
            return
        b = s & -s
        r = s ^ b
        q = r & ~adj[b.bit_length()-1]
        if a(r) == a(s):
            yield from gen(r,m)
        if 1+a(q) == a(s):
            yield from gen(q,m|b)
    s = (1 << len(g))-1
    ans = a(s), tuple(gen(s,0))
    a.cache_clear()
    return ans

g = nx.cycle_graph(5)
repaircounts = Counter()
for t,a in enumerate((0,2,5,8),1):
    x,y = g[a]
    n = len(g)
    g.remove_node(a)
    nx.add_path(g,(a,n,n+1,n+2))
    g.add_edges_from(it.product((x,y),(a,n+2)))
    def pent(p):
        if len(p)==5:
            if p[1]<p[-1] and p[0] in g[p[-1]]:
                yield frozenset(tuple(sorted((v,p[i-1]))) for i,v in enumerate(p))
        else:
            for v in g[p[-1]]:
                if v>p[0] and v not in p:
                    yield from pent(p+(v,))
    ps = [q for u in g for q in pent((u,))]
    hits = set()
    def hit(s):
        q = next((q for q in ps if q.isdisjoint(s)), None)
        if q is None:
            assert len(s)==t+1
            hits.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in q:
                hit(s|{e})
    hit(set())
    for F in sorted(hits):
        h = g.copy()
        for u,v in F:
            n = len(h)
            h.remove_edge(u,v)
            nx.add_path(h,(u,n,n+1,v))
        repaircounts[t] += 1
        key = (t,nx.weisfeiler_lehman_graph_hash(h))
        if any(nx.is_isomorphic(h,blocks[i][2]) for i in seen[key]):
            continue
        seen[key].append(len(blocks))
        alpha,ms = maxima(h)
        assert 2*len(h)-5*alpha == -1
        blocks.append((t,F,h,alpha,ms))
print("labeled repairs and exact isomorphism representatives:",
      dict(repaircounts),dict(Counter(b[0] for b in blocks)),flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def pack(g):
    return sum(x << (6*i) for i,x in enumerate(g))
@cache
def unpack(g):
    return tuple((g >> (6*i)) & 63 for i in range(6))
def relmove(r,p):
    z = 0
    for i in bits(r):
        old = (i//4 & 1,i//8,i & 1,(i//2)&1)
        a,b,c,d = (old[k] for k in p)
        z |= 1 << (4*(a+2*b)+c+2*d)
    return z
P = [(i,1-i,2+j,3-j) for i,j in it.product(range(2),repeat=2)]
P += [p[2:]+p[:2] for p in P]
@cache
def rperm(r,p):
    return relmove(r,p)
@cache
def gperm(g,p):
    v = unpack(g)
    return pack(tuple(v[pairs.index(tuple(sorted((p[i],p[j]))))] for i,j in pairs))
swap = (2,3,0,1)

primitive = {}
for bi,(_,_,h,alpha,ms) in enumerate(blocks):
    n = len(h)
    # Exact walk lengths 0..5, including length zero for repeated terminals.
    walk = [[0]*n for _ in range(n)]
    for v in range(n):
        S = {v}
        for ell in range(6):
            for w in S:
                walk[v][w] |= 1<<ell
            S = {y for x in S for y in h[x]}
        assert walk[v][v] & 42 == 0
    vm = [sum(1<<i for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    allm = (1<<len(ms))-1
    ports = list(it.combinations(range(n),2))
    tabs = []
    for u,v in ports:
        x,y = vm[u],vm[v]
        tabs.append((allm & ~(x|y),x & ~y,y & ~x,x&y))
    for j,(c,d) in enumerate(ports):
        Y = tabs[j]
        for i in range(j+1):
            a,b = ports[i]
            X = tabs[i]
            r = sum(bool(x&y)<<(4*u+v) for u,x in enumerate(X) for v,y in enumerate(Y))
            gg = pack((walk[a][b],walk[a][c],walk[a][d],walk[b][c],walk[b][d],walk[c][d]))
            primitive.setdefault((r,gg),((bi,(a,b,c,d)),))
raw = list(primitive.items())
for (r,g),((bi,vs),) in raw:
    for p in P:
        primitive.setdefault((rperm(r,p),gperm(g,p)),((bi,tuple(vs[i] for i in p)),))

# Removing entries from the relation makes agreement harder; removing walk
# lengths makes odd girth easier to satisfy. Thus jointly smaller profiles
# suffice for a negative result, even if a replaced block is not planar
# with the others. All retained profiles have actual block witnesses.
def minima(d):
    byrel = defaultdict(list)
    for r,g in d:
        byrel[r].append(g)
    keep = {}
    groups = {}
    for r in sorted(byrel,key=lambda r:(r.bit_count(),r)):
        prior = [arr for q,arr in groups.items() if q&r == q]
        prior = np.concatenate(prior) if prior else np.empty(0,dtype=np.uint64)
        gs = []
        for g in sorted(byrel[r],key=lambda g:(g.bit_count(),g)):
            if len(prior) and np.any((prior & np.uint64(g))==prior):
                continue
            if any((v&g)==v for v in gs):
                continue
            gs.append(g)
            keep[r,g] = d[r,g]
        if gs:
            groups[r] = np.array(gs,dtype=np.uint64)
    return keep

A = minima(primitive)
def group(L):
    d = defaultdict(dict)
    for (r,g),w in L.items():
        d[r][g] = w
    return d
LA = group(A)
print("primitive oriented (relation,metric) profiles; minimal profiles, distinct "
      "relations on minima:",len(primitive),len(A),len(LA),flush=True)

# C[x][y] encodes all sums of two lengths which are still at most five.
C = [[sum(1<<z for z in {i+j for i in bits(x) for j in bits(y) if i+j<=5})
      for y in range(64)] for x in range(64)]
@cache
def comp(a,b):
    return sum(1<<(4*i+k) for i,k in it.product(range(4),repeat=2)
               if any((a>>(4*i+j)) & (b>>(4*j+k)) & 1 for j in range(4)))

@lru_cache(maxsize=250000)
def glue(g,h):
    ab,ax,ay,bx,by,xy = unpack(g)
    uv,xc,xd,yc,yd,cd = unpack(h)
    z = xy|uv
    if C[z][z] & 42:
        return -1
    def through(ax,ay,bx,by):
        return C[ax][bx] | C[ay][by] | C[C[ax][z]][by] | C[C[ay][z]][bx]
    return pack((ab|through(ax,ay,bx,by),through(ax,ay,xc,yc),through(ax,ay,xd,yd),
                 through(bx,by,xc,yc),through(bx,by,xd,yd),cd|through(xc,yc,xd,yd)))

@lru_cache(maxsize=300000)
def short(g):
    # A shortest odd walk on the four-terminal metric multigraph contains
    # a simple odd cycle, allowing a pair of parity-distinct parallel edges.
    a,b,c,d,e,f = unpack(g)
    if any(C[x][x] & 42 for x in (a,b,c,d,e,f)):
        return True
    for x,y,z in ((a,b,d),(a,c,e),(b,c,f),(d,e,f)):
        if C[C[x][y]][z] & 42:
            return True
    for x,y,z,w in ((a,d,f,c),(a,e,f,b),(b,d,e,c)):
        if C[C[x][y]][C[z][w]] & 42:
            return True
    return False

def verify(desc):
    h = len(desc)
    uf = nx.utils.UnionFind()
    for i,(bi,vs) in enumerate(desc):
        for v in blocks[bi][2]:
            uf[i,v]
        k = (i+1)%h
        for u,v in zip(vs[2:],desc[k][1][:2]):
            uf.union((i,u),(k,v))
    cs = sorted(sorted(c) for c in uf.to_sets())
    w = list(map(len,cs))
    mp = {v:i for i,c in enumerate(cs) for v in c}
    q = nx.Graph()
    q.add_nodes_from(range(len(cs)))
    for i,(bi,_) in enumerate(desc):
        q.add_edges_from((mp[i,u],mp[i,v]) for u,v in blocks[bi][2].edges)
    assert nx.number_of_selfloops(q)==0
    og = 999
    for v in q:
        d = nx.single_source_shortest_path_length(q,v)
        og = min(og,min((d[x]+d[y]+1 for x,y in q.edges if d[x]%2==d[y]%2),default=999))
    assert og>=7
    if not nx.check_planarity(q)[0]:
        return "nonplanar"
    formula = WCNF()
    for u,v in q.edges:
        formula.append([-u-1,-v-1])
    for u,x in enumerate(w):
        formula.append([u+1], weight=x)
    with RC2(formula) as solver:
        model = {v-1 for v in solver.compute() if v>0}
        W = sum(w)
        M = W-solver.cost
    assert sum(w[i] for i in model)==M and all(not ({u,v}<=model) for u,v in q.edges)
    assert M<sum(blocks[b][3] for b,_ in desc) and 2*W>5*M
    print("CERTIFICATE cyclic (t,F,ordered incoming and outgoing vertices), quotient "
          "edges, weights, simple, planar, odd girth, W,M,2W-5M:",
          [(blocks[b][:2],vs) for b,vs in desc], sorted(q.edges),w,True,True,og,W,M,2*W-5*M,
          flush=True)
    raise SystemExit

def rings(h,L,R):
    tested = bad = survives = 0
    reject = Counter()
    for a,da in L.items():
        for b,db in R.items():
            tested += len(da)*len(db)
            if a & rperm(b,swap):
                continue
            for g,u in da.items():
                for j,v in db.items():
                    bad += 1
                    if not short(g|gperm(j,swap)):
                        survives += 1
                        if survives<=100:
                            reject[verify(u+v)] += 1
    print("ring size; minimal profile pairs, empty signature intersection, empty "
          "after exact odd-girth filter, examined representatives:",
          h,tested,bad,survives,dict(reject),flush=True)

rings(2,LA,LA)

# Keep a two-block half only if it can have an empty ring match against
# some primitive or some two-block half, even with geometry ignored.
def relmin(seq):
    ans = []
    for m in sorted(set(seq),key=int.bit_count):
        if not any((q&m)==q for q in ans):
            ans.append(m)
    return ans
ra = relmin(LA)
rb = relmin(comp(x,y) for x in ra for y in ra)
opp = [rperm(z,swap) for z in relmin(ra+rb)]
@cache
def relevant(r):
    return any(not (r&o) for o in opp)

work = [(a,b,comp(a,b)) for a in LA for b in LA if relevant(comp(a,b))]
nwork = sum(len(LA[a])*len(LA[b]) for a,b,_ in work)
print("geometry-free minimal primitive/product counts, potentially obstructing "
      "product relation pairs and metric pairs:",len(ra),len(rb),len(work),nwork,flush=True)
B = {}
complete = True
for idx,(a,b,r) in enumerate(work):
    if time.monotonic()-start > 210:
        complete = False
        break
    for g,u in LA[a].items():
        for j,v in LA[b].items():
            z = glue(g,j)
            if z>=0:
                B.setdefault((r,z),u+v)
print("product enumeration complete, distinct relevant half profiles, elapsed:",
      complete,len(B),round(time.monotonic()-start,1),flush=True)
if complete:
    B = minima(B)
    LB = group(B)
    print("minimal relevant two-block halves, distinct relations:",len(B),len(LB),flush=True)
    rings(3,LA,LB)
    rings(4,LB,LB)
```
