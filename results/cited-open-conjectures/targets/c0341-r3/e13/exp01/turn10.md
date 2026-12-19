```python
import itertools as it, time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

# Simultaneously test every 5--8-unit skeleton having a degree-five
# terminal. Its five rim labels are forced to 1 by the unit triangles.
a = 0
dist = nx.single_source_shortest_path_length(G,a)
b, = [v for v in G if dist[v]==3]
Y, = nx.cycle_basis(G.subgraph([v for v in G if dist[v]==2]))
Y = Y[Y.index(min(Y)):]+Y[:Y.index(min(Y))]
if Y[1]>Y[-1]: Y = Y[:1]+Y[:0:-1]
X = []
for u,v in zip(Y,Y[1:]+Y[:1]):
    x, = set(G[u]) & set(G[v]) & set(G[a])
    X.append(x)
fixed = {edge(a,x):4 for x in X}
fixed.update({edge(X[i],X[(i+1)%5]):1 for i in range(5)})
sp = [edge(b,y) for y in Y]
step = [(edge(y,Y[(i+1)%5]),edge(y,X[i]),edge(X[i],Y[(i+1)%5]))
        for i,y in enumerate(Y)]
assert len(set(fixed)|set(sp)|set(it.chain.from_iterable(step)))==30
print("center, antipode, outer ring, inner mediators",a,b,Y,X,flush=True)

cycles = []
def visit(P):
    u = P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    if len(P)<7:
        for v in G[u]:
            if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]):
                visit(P+[v])
for u in G: visit([u])
R = {}
for c in cycles:
    for f in range(1,1<<len(c)):
        if not f.bit_count()%2: continue
        row = []; rhs = 9*((f.bit_count()-1)//2)
        for t,e in enumerate(c):
            z = 1 if f>>t&1 else -1
            if e in fixed: rhs -= z*fixed[e]
            else: row.append((e,z))
        row = tuple(sorted(row))
        if sum(4 if z==1 else -1 for e,z in row)>rhs:
            R[row] = min(R.get(row,rhs),rhs)
out = Solver(name="g4")
counter = it.count(1)
def new(): return next(counter)
eq = {(e,p):new() for e in range(30) for p in range(1,5)}
for e in range(30):
    vs = [eq[e,j] for j in range(1,5)]
    out.add_clause(vs)
    for x,y in it.combinations(vs,2): out.add_clause([-x,-y])
    if e in fixed: out.add_clause([eq[e,fixed[e]]])
ge = {}
for e in range(30):
    for j in (2,3,4):
        g = ge[e,j] = new()
        for p in (1,2,3,4):
            out.add_clause([-eq[e,p],g if p>=j else -g])
for r,rhs in R.items():
    for vals in it.product(range(1,5),repeat=len(r)):
        if sum(z*j for (e,z),j in zip(r,vals))!=rhs+1: continue
        out.add_clause([(-ge[e,j] if z==1 else ge[e,j+1])
                        for (e,z),j in zip(r,vals) if (z==1 and j>1) or (z==-1 and j<4)])
cap = CardEnc.atmost([eq[e,4] for e in range(30) if e not in fixed],
                     bound=3,top_id=new(),encoding=1)
for cl in cap.clauses: out.add_clause(cl)
counter = it.count(cap.nv+1)

P = [s for s in range(128) if s.bit_count()==3]
A = 7
inner = [s for s in P if not s&A]
assert len(inner)==4
assert all((u&v).bit_count()>=2 for u in inner for v in inner)
def ok(u,v,p):
    return 3-p<=(u&v).bit_count()<=4-p
# Independently verify the endpoint criterion using actual disjoint 3-sets.
K = np.array([[not(x&y) for y in P] for x in P])
walk = [np.eye(35,dtype=bool)]
for _ in range(8): walk.append(walk[-1]@K)
assert all(np.array_equal(walk[2*p]&walk[9-2*p],
                          np.array([[ok(x,y,p) for y in P] for x in P]))
           for p in range(1,5))

# Each transition table consists of 64 bits, one per local label triple.
# All entries are certified by trying the four possible mediator colors.
trip = list(it.product(range(1,5),repeat=3))
tid = {j:i for i,j in enumerate(trip)}
rel = {(u,v):sum(1<<j for j,(p,q,r) in enumerate(trip)
                 if ok(u,v,p) and any(ok(u,x,q) and ok(v,x,r) for x in inner))
       for u in P for v in P}
def cells(*sets):
    return [c for pattern in it.product((0,1),repeat=len(sets))
            if (c:=sum(1<<i for i in range(7) if all((x>>i&1)==v
                                                     for x,v in zip(sets,pattern))))]
def partition(*sets):
    C = cells(*sets)
    out = {}
    for y in P:
        out.setdefault(tuple((y&c).bit_count() for c in C),[]).append(y)
    return list(out.values())
def union(vals):
    z = 0
    for v in vals: z |= v
    return z
sigs = []
for B in [L[0] for L in partition(A)]:
    for Z in [L[0] for L in partition(A,B)]:
        L = partition(A,B,Z)
        zero, = [i for i,S in enumerate(L) if Z in S]
        assert L[zero]==[Z]
        rr = [[union(rel[u,v] for v in T) for T in L] for u in [S[0] for S in L]]
        # The group fixing (A,B,Z) acts transitively on each state.
        # Check row independence of the representative before using it.
        assert all(union(rel[u,v] for v in T)==rr[i][j]
                   for i,S in enumerate(L) for u in S for j,T in enumerate(L))
        spoke = [(B&S[0]).bit_count() for S in L]
        nexts = [[sum(1<<j for j,v in enumerate(row) if v>>code&1) for row in rr]
                 for code in range(64)]
        sm = [sum(1<<j for j,v in enumerate(spoke) if 3-p<=v<=4-p) for p in range(1,5)]
        sigs.append((B,Z,zero,rr,spoke,nexts,sm))
print("canonical (center, antipode, first ring color) types",len(sigs),
      "orbit-state counts",sorted(Counter(len(s[3]) for s in sigs).items()),flush=True)

def accepts(sig,p):
    B,Z,zero,rr,spoke,nexts,sm = sig
    cur = (1<<zero)&sm[p[sp[0]]-1]
    for i,es in enumerate(step):
        row = nexts[tid[tuple(p[e] for e in es)]]
        val = 0
        while cur:
            bit = cur&-cur; cur ^= bit
            val |= row[bit.bit_length()-1]
        cur = val & sm[p[sp[(i+1)%5]]-1]
        if not cur: return False
    return bool(cur>>zero&1)

# Add a universal obstruction to this whole type: SAT must choose labels
# on which NO path through these five orbit layers closes. Forward Horn
# implications suffice because reachability variables can take their
# least values. Label / local-relation predicates are shared across types.
triple_var = []
for es in step:
    vs = []
    for ps in trip:
        g = new()
        out.add_clause([-eq[e,p] for e,p in zip(es,ps)]+[g])
        vs.append(g)
    triple_var.append(vs)
rel_cache = {}
def relation(i,mask):
    if (i,mask) not in rel_cache:
        g = rel_cache[i,mask] = new()
        while mask:
            z = mask&-mask; mask ^= z
            out.add_clause([-triple_var[i][z.bit_length()-1],g])
    return rel_cache[i,mask] if False else g if 'g' in locals() else rel_cache[i,mask]
spokeg = {}
for i,e in enumerate(sp):
    for r in range(4):
        h = spokeg[i,r] = new()
        for j in range(1,5):
            if 3-j<=r<=4-j: out.add_clause([-eq[e,j],h])

def exclude(sig):
    B,Z,zero,rr,rs,_,_ = sig
    cur = {zero:spokeg[0,rs[zero]]}
    for i in range(5):
        dst = range(len(rs)) if i<4 else [zero]
        target = {}
        for j in dst:
            h = new()
            for u,source in cur.items():
                mask = rr[u][j]
                if mask:
                    out.add_clause([-source,-relation(i,mask),h])
            if i<4:
                g = target[j] = new()
                out.add_clause([-h,-spokeg[i+1,rs[j]],g])
            else: out.add_clause([-h])
        cur = target

chosen = []
while time.monotonic()-start<245:
    out.conf_budget(18000)
    sat = out.solve_limited()
    if sat is None:
        print("SAT search ongoing, types installed",len(chosen),
              "seconds",round(time.monotonic()-start,1),flush=True)
        continue
    if not sat:
        print("EXACT ZERO: all eligible degree-five 5--8-unit skeletons,",
              len(chosen),"terminal types suffice; seconds",round(time.monotonic()-start,1))
        print("type representatives (antipode mask, first outer mask):",chosen)
        break
    M = set(out.get_model())
    p = [next(j for j in range(1,5) if eq[e,j] in M) for e in range(30)]
    assert 5<=p.count(4)<=8 and all(sum(z*p[e] for e,z in r)<=rhs for r,rhs in R.items())
    hits = [s for s in sigs if accepts(s,p)]
    if not hits:
        print("FRACTIONAL PRICING NEEDED","".join(map(str,p)),flush=True)
        break
    sig = min(hits,key=lambda s:(len(s[3]),s[0],s[1]))
    assert (sig[0],sig[1]) not in chosen
    chosen.append((sig[0],sig[1]))
    exclude(sig)
    if len(chosen)<=3 or len(chosen)%5==0:
        print("type",len(chosen),chosen[-1],"seed","".join(map(str,p)),
              "types coloring this seed",len(hits),"seconds",round(time.monotonic()-start,1),
              flush=True)
else:
    print("unfinished; types installed",chosen)
```
