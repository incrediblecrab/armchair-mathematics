```python
import itertools as it, time
from functools import lru_cache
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

a = 0
dist = nx.single_source_shortest_path_length(G,a)
b, = [v for v in G if dist[v]==3]
Y, = nx.cycle_basis(G.subgraph([v for v in G if dist[v]==2]))
Y = Y[Y.index(min(Y)):]+Y[:Y.index(min(Y))]
if Y[1]>Y[-1]: Y = Y[:1]+Y[:0:-1]
X = []
for i in range(5):
    x, = set(G[Y[i]]) & set(G[Y[(i+1)%5]]) & set(G[a])
    X.append(x)

# Four unit spokes. X[0] is the only exceptional inner color; guess it.
# The other four inner colors are independent choices once it is fixed:
# their three common rim edges have forced label 1 and overlap >=2.
D = {e:(1,2,3,4) for e in range(30)}
xc = edge(a,X[0])
D[xc] = (1,2,3)
for i in range(1,5): D[edge(a,X[i])] = (4,)
for i in range(1,4): D[edge(X[i],X[i+1])] = (1,)
sp = [edge(b,y) for y in Y]
step = []
mode = []
for i in range(5):
    es = [edge(Y[i],Y[(i+1)%5]),edge(Y[i],X[i]),edge(X[i],Y[(i+1)%5])]
    if i in (1,4):
        es.append(edge(X[0],X[i]))
    step.append(es)
    mode.append("fixed" if i==0 else "near" if len(es)==4 else "free")
assert len({xc,*sp,*it.chain.from_iterable(step)})==23
print("degree four: center, antipode, outer ring, inner mediators",a,b,Y,X,flush=True)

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
        r = []; h = 9*((f.bit_count()-1)//2)
        for j,e in enumerate(c):
            z = 1 if f>>j&1 else -1
            if len(D[e])==1: h -= z*D[e][0]
            else: r.append((e,z))
        r = tuple(sorted(r))
        if sum(max(z*p for p in D[e]) for e,z in r)>h:
            R[r] = min(R.get(r,h),h)
out = Solver(name="g4")
counter = it.count(1)
def new(): return next(counter)
eq = {(e,p):new() for e in range(30) for p in range(1,5)}
for e in D:
    out.add_clause([eq[e,p] for p in D[e]])
    for p,q in it.combinations(range(1,5),2): out.add_clause([-eq[e,p],-eq[e,q]])
ge = {}
for e in D:
    for j in (2,3,4):
        h = ge[e,j] = new()
        for p in D[e]: out.add_clause([-eq[e,p],h if p>=j else -h])
for r,h in R.items():
    for vals in it.product(*(D[e] for e,z in r)):
        if sum(z*p for (e,z),p in zip(r,vals))!=h+1: continue
        cl = []
        for (e,z),p in zip(r,vals):
            if z==1 and p>min(D[e]): cl.append(-ge[e,p])
            if z==-1 and p<max(D[e]): cl.append(ge[e,p+1])
        out.add_clause(cl)
more = [eq[e,4] for e in D if len(D[e])>1 and 4 in D[e]]
out.add_clause(more)
cap = CardEnc.atmost(more,bound=4,top_id=new(),encoding=1)
for cl in cap.clauses: out.add_clause(cl)
counter = it.count(cap.nv+1)

P = [s for s in range(128) if s.bit_count()==3]
A = 7
inner = [x for x in P if not x&A]
ov = np.array([[(u&v).bit_count() for v in P] for u in P])
ok = [None]+[(3-p<=ov)&(ov<=4-p) for p in range(1,5)]
walk = np.eye(35,dtype=bool)
walks = [walk]
for _ in range(8): walks.append(walks[-1]@(ov==0))
assert all(np.array_equal(walks[2*p]&walks[9-2*p],ok[p]) for p in range(1,5))

@lru_cache(None)
def partition(*sets):
    cells = [c for bits in it.product((0,1),repeat=len(sets))
             if (c:=sum(1<<j for j in range(7) if all((x>>j&1)==v
                                                    for x,v in zip(sets,bits))))]
    groups = {}
    for i,y in enumerate(P):
        groups.setdefault(tuple((y&c).bit_count() for c in cells),[]).append(i)
    return list(groups.values())

types = []
for bs in partition(A):
    B = P[bs[0]]
    for cs in partition(A,B):
        C = P[cs[0]]
        for zs in partition(A,B,C):
            zi = zs[0]
            L = partition(A,B,C,P[zi])
            types.append((len(L),B,C,zi))
types.sort()
print("canonical (antipode,exceptional inner,first outer) types",len(types),flush=True)

def compatible(r,p):
    return 3-p<=r<=4-p
@lru_cache(None)
def concrete(mode,C,labels):
    p,q,r,*rest = labels
    if mode=="fixed":
        j = P.index(C)
        return ok[p] & ok[q][:,j,None] & ok[r][None,:,j]
    result = np.zeros((35,35),dtype=bool)
    for x in inner:
        if rest and not compatible((C&x).bit_count(),rest[0]): continue
        j = P.index(x)
        result |= ok[q][:,j,None] & ok[r][None,:,j]
    return ok[p] & result

def choose(p):
    answers = {}
    for _,B,C,zi in types:
        if not compatible((C&A).bit_count(),p[xc]): continue
        if (B,C) not in answers:
            k = P.index(B)
            reach = np.diag(ok[p[sp[0]]][k])
            for i,es in enumerate(step):
                reach = reach @ concrete(mode[i],C,tuple(p[e] for e in es))
                reach &= ok[p[sp[(i+1)%5]]][k][None,:]
            answers[B,C] = reach.diagonal()
        if answers[B,C][zi]: return B,C,zi
    return None

def OR(xs):
    ans = 0
    for v in xs: ans |= v
    return ans

@lru_cache(None)
def masks(mode,C):
    d = 4 if mode=="near" else 3
    vals = list(it.product(range(1,5),repeat=d))
    T = [[sum(1<<k for k,ps in enumerate(vals) if compatible(r,ps[j]))
          for r in range(4)] for j in range(d)]
    def bits(u,v):
        h = T[0][(u&v).bit_count()]
        if mode=="fixed":
            return h & T[1][(u&C).bit_count()] & T[2][(v&C).bit_count()]
        return h & OR(T[1][(u&x).bit_count()] & T[2][(v&x).bit_count()] &
                      (T[3][(x&C).bit_count()] if mode=="near" else -1)
                      for x in inner)
    return [[bits(u,v) for v in P] for u in P]

# Shared decision diagrams for implications "local label tuple in mask
# => relation holds". 0 denotes false; -1 denotes unconditional true.
@lru_cache(None)
def pred(es,mask):
    if not mask: return 0
    if mask==(1<<(4**len(es)))-1: return -1
    stride = 4**(len(es)-1)
    submask = (1<<stride)-1
    H = [pred(es[1:],(mask>>(j*stride))&submask) for j in range(4)]
    if len(set(H))==1: return H[0]
    g = new()
    for j,h in enumerate(H,1):
        if h: out.add_clause([-eq[es[0],j],g]+([-h] if h!=-1 else []))
    return g

@lru_cache(None)
def unary(e,r):
    return pred((e,),sum(1<<(p-1) for p in range(1,5) if compatible(r,p)))

def imply(inputs,g):
    if 0 not in inputs:
        out.add_clause([-h for h in inputs if h!=-1]+([g] if g else []))

def exclude(B,C,zi):
    L = partition(A,B,C,P[zi])
    z, = [i for i,S in enumerate(L) if zi in S]
    assert L[z]==[zi]
    rs = [(B&P[S[0]]).bit_count() for S in L]
    seed = new()
    imply((unary(xc,(A&C).bit_count()),unary(sp[0],rs[z])),seed)
    cur = {z:seed}
    for i,es in enumerate(step):
        mat = masks(mode[i],C)
        nxt = {}
        for j in (range(len(L)) if i<4 else [z]):
            dst = new() if i<4 else 0
            if i<4: nxt[j] = dst
            spoke = unary(sp[(i+1)%5],rs[j]) if i<4 else -1
            for u,source in cur.items():
                m = OR(mat[L[u][0]][v] for v in L[j])
                # Validate that the quotient preserves extension from
                # every individual color reachable in the source orbit.
                assert all(OR(mat[w][v] for v in L[j])==m for w in L[u][1:])
                if m: imply((source,spoke,pred(tuple(es),m)),dst)
        cur = nxt

chosen = set()
nextlog = 30
while time.monotonic()-start<250:
    out.conf_budget(14000)
    sat = out.solve_limited()
    if sat is None:
        if time.monotonic()-start>=nextlog:
            print("continuing SAT proof",len(chosen),"types",round(time.monotonic()-start,1),
                  flush=True)
            nextlog += 30
        continue
    if not sat:
        print("EXACT ZERO: all eligible 5--8-unit icosahedral skeletons with a"
              " degree-four terminal; all profiles admit (7:3).",
              len(chosen),"types; seconds",round(time.monotonic()-start,2),flush=True)
        print("type certificate (antipode,exceptional inner,first outer)",
              sorted((B,C,P[zi]) for B,C,zi in chosen))
        break
    M = set(out.get_model())
    p = [next(j for j in D[e] if eq[e,j] in M) for e in range(30)]
    assert 5<=p.count(4)<=8 and all(sum(z*p[e] for e,z in r)<=h for r,h in R.items())
    sig = choose(p)
    if sig is None:
        print("FRACTIONAL PRICING NEEDED","".join(map(str,p)),flush=True)
        break
    assert sig not in chosen
    chosen.add(sig)
    exclude(*sig)
    if len(chosen)<=3 or len(chosen)%20==0:
        print("types installed",len(chosen),"seed","".join(map(str,p)),
              "seconds",round(time.monotonic()-start,2),flush=True)
else:
    print("unfinished",len(chosen),"valid exclusion types; no global bound claimed")
```
