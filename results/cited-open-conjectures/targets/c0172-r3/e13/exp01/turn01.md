```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import product, combinations
from collections import Counter
import sys, time

work = Path(mkdtemp(prefix="hubdisk-", dir=".")).resolve()
src = r'''
from itertools import permutations
from functools import lru_cache

def sat(m):
    return 15 if m.bit_count() >= 3 else m

S = [(u,r,a,b) for u in range(4) for r in range(4)
     for a in range(1,16) if sat(a)==a and a>>r&1
     for b in range(1,16) if sat(b)==b and b>>u&1]
ix = {s:i for i,s in enumerate(S)}
N = len(S)
assert N == 400
one = tuple(1<<i for i in range(N))
cm = [sum(one[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]

class Table:
    def __init__(self, rows):
        self.rows = tuple(rows)

@lru_cache(maxsize=75000)
def img(t, m):
    z = 0
    while m:
        p = m & -m
        z |= t.rows[p.bit_length()-1]
        m -= p
    return z

P = []
for p in permutations(range(4)):
    pm = [sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)]
    P.append(Table(one[ix[p[u],p[r],pm[a],pm[b]]] for u,r,a,b in S))
orbits = {}
covered = set()
for i in range(N):
    if i not in covered:
        o = {t.rows[i].bit_length()-1:t for t in P}
        orbits[i] = o
        covered.update(o)
assert len(covered) == N

def lift(f):
    rows = [0]*N
    for i,orbit in orbits.items():
        m = f(i)
        for j,t in orbit.items():
            rows[j] = img(t,m)
    return Table(rows)

def mul(t,w):
    return lift(lambda i:img(w,t.rows[i]))

I = Table(one)
def step(i, core):
    u,r,a,b = S[i]
    out = 0
    for v in range(4):
        bit = 1<<v
        if core and sat(a|bit)==15:
            out |= one[ix[v,r,(1<<u)|(1<<r),sat(b|bit)]]
        if not core and sat(b|bit)==15:
            out |= one[ix[u,v,sat(a|bit),(1<<u)|(1<<r)]]
    return out
C = lift(lambda i:step(i,True))
R = lift(lambda i:step(i,False))
add = {k:Table(one[ix[u,r,sat(a|k),b]] for u,r,a,b in S)
       for k in range(16)}

def face(children, hub):
    # The closing chord joins the first and last core vertices.
    # A child retires its first core vertex, but not its last.
    def row(i):
        u = S[i][0]
        ans = 0
        for v in range(4):
            for h in (range(4) if hub else [-1]):
                hb = 0 if h<0 else 1<<h
                dp = {(1<<u if hub else 15):add[(1<<v)|hb].rows[i]}
                for j,t in enumerate(children):
                    nxt = {}
                    for seen,m in dp.items():
                        y = img(t,m)
                        if j+1==len(children):
                            if sat(seen|(1<<v))==15:
                                ans |= img(add[(1<<u)|hb], y & cm[v])
                        elif seen==15:
                            nxt[15] = nxt.get(15,0) | img(add[hb],y)
                        else:
                            for c,mask in enumerate(cm):
                                part = y & mask
                                if part:
                                    k = sat(seen|(1<<c))
                                    nxt[k] = nxt.get(k,0) | img(add[hb],part)
                    dp = nxt
        return ans
    return lift(row)

def trace2(t,w):
    return sum(len(orb) for i,orb in orbits.items() if img(w,t.rows[i]) & one[i])

def stargraph(ks):
    # Core perimeter 0..8; a central triangle with three quadrilateral hub leaves.
    L = sum(ks)
    n = 12+L
    tri = [(0,3,6)]
    for j in range(3):
        q = [(3*j+i)%9 for i in range(4)]
        tri.extend((9+j,a,b) for a,b in zip(q,q[1:]+q[:1]))
    def r(i): return 12+i%L
    p = 0
    for u,k in enumerate(ks):
        for t in range(k):
            tri.append((u,r(p+t),r(p+t+1)))
        p += k
        tri.append((u,(u+1)%9,r(p)))
    adj = [set() for _ in range(n)]
    for a,b,c in tri:
        assert len({a,b,c})==3
        for x,y in ((a,b),(b,c),(c,a)):
            adj[x].add(y)
            adj[y].add(x)
    return adj,tri
'''
(work/"hubdp.py").write_text(src)
sys.path.insert(0,str(work))
import hubdp as d
from pysat.solvers import Solver

def original(adj):
    n = len(adj)
    var = lambda v,c: 1+4*v+c
    clauses = []
    for v,nb in enumerate(adj):
        clauses.append([var(v,c) for c in range(4)])
        clauses.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
        for bad in combinations(range(4),min(len(nb),3)-1):
            clauses.append([var(w,c) for w in sorted(nb) for c in range(4) if c not in bad])
    with Solver(name='g3', bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        pos = set(x for x in s.get_model() if x>0)
    colors = [next(c for c in range(4) if var(v,c) in pos) for v in range(n)]
    seen = [len({colors[w] for w in nb}) for nb in adj]
    assert sum(max(0,min(len(nb),3)-a) for nb,a in zip(adj,seen))==0
    return ''.join(map(str,colors)), ''.join(map(str,seen))

start = time.monotonic()
print("workspace",work,"start-state orbits",len(d.orbits),flush=True)
edge = [d.C,d.mul(d.R,d.C)]
words = list(product(range(2),repeat=3))
leaf = {w:d.face([edge[k] for k in w],True) for w in words}
print("quadrilateral leaf tables",
      [(w,sum(x.bit_count() for x in t.rows)) for w,t in leaf.items()],flush=True)
pairs = {(a,b):d.mul(leaf[a],leaf[b]) for a,b in product(words,repeat=2)}
count,lo,hi = Counter(),{},{}
example = None
for a,b,c in product(words,repeat=3):
    ks = a+b+c
    L = sum(ks)
    if L<4:
        continue
    adj,tri = d.stargraph(ks)
    fs = {tuple(sorted(t)) for t in tri}
    assert len(fs)==2*len(adj)-2-L and sum(map(len,adj))==2*(3*len(adj)-3-L)
    bare = not any((u,v,w) not in fs for u,nb in enumerate(adj)
                   for v in nb if u<v for w in nb & adj[v] if v<w)
    tr = d.trace2(pairs[a,b],leaf[c])
    cert = original(adj)
    if not tr or cert is None:
        import networkx as nx
        G = nx.from_dict_of_lists(dict(enumerate(adj)))
        ok,emb = nx.check_planarity(G)
        if ok: emb.check_structure()
        print("EXCEPTION",ks,"bare",bare,"trace",tr,"original certificate",cert,
              "planar",ok,"edges",sorted(G.edges()),flush=True)
        if cert is None:
            from pysat.formula import WCNF
            from pysat.examples.rc2 import RC2
            f = WCNF()
            for v,nb in enumerate(adj):
                x = lambda w,i: 1+4*w+i
                f.append([x(v,i) for i in range(4)])
                for i,j in combinations(range(4),2): f.append([-x(v,i),-x(v,j)])
                for level in range(1,min(3,len(nb))+1):
                    z = 4*len(adj)+3*v+level
                    f.append([z],weight=1)
                    for bad in combinations(range(4),level-1):
                        f.append([-z]+[x(w,i) for w in nb for i in range(4) if i not in bad])
            with RC2(f) as opt:
                opt.compute()
                print("original D*",opt.cost)
        break
    key = (L,bare)
    count[key] += 1
    lo[key] = min(lo.get(key,tr),tr)
    hi[key] = max(hi.get(key,tr),tr)
    if bare and (example is None or tr<example[0]):
        example = tr, ks, cert
else:
    print("(rim, no separating triangle): (labeled cases, min trace, max trace)")
    print({k:(count[k],lo[k],hi[k]) for k in sorted(count)})
    print("minimum-trace bare witness (trace, rim advances, (colors, open-neighborhood counts))",example)
print("seconds",round(time.monotonic()-start,2))
```
