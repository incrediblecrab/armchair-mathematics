```python
import itertools as it
import time
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

# Finish the nonconsecutive-exceptions case without prescribing either
# exceptional color. The two unequal rim labels at an exceptional spoke
# q must be 4-q and 5-q, by the triangles with its regular neighbors.
A,F = 7,56
X,Y = [1,5,11,7,8],[2,6,4,10,9]
a,b = 0,3
rim = [edge(X[i],X[(i+1)%5]) for i in range(5)]
sp = [edge(b,y) for y in Y]
step = [(edge(y,Y[(i+1)%5]),edge(y,X[i]),edge(X[i],Y[(i+1)%5]))
        for i,y in enumerate(Y)]
order = [1,2,3,4,0]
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
for u in G:
    visit([u])
signed = [(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(c)),
           9*((f.bit_count()-1)//2))
          for c in cycles for f in range(1,1<<len(c)) if f.bit_count()%2]

P = [s for s in range(128) if s.bit_count()==3]
V = np.array([[(u&v).bit_count() for v in P] for u in P])
def fits(r,p):
    return 3-p<=r<=4-p
walk = [np.eye(35,dtype=bool)]
for _ in range(8):
    walk.append(walk[-1]@(V==0))
for p in range(1,5):
    assert np.array_equal(walk[2*p]&walk[9-2*p],(3-p<=V)&(V<=4-p))

# X[1] is the regular mediator shared by both exceptions. By a palette
# permutation fix its color to F. X[3] and X[4] can still independently
# take any of the four triples disjoint from A; their rim is automatic.
reg = [j for j,c in enumerate(P) if not c&A]
fi = P.index(F)
assert fi in reg and all(fits(int(V[u,v]),1) for u in reg for v in reg)
trip = list(it.product(range(1,5),repeat=3))
code = {t:i for i,t in enumerate(trip)}
T = np.array([[sum(1<<k for k,t in enumerate(trip) if fits(r,t[j]))
               for r in range(4)] for j in range(3)],dtype=np.uint64)

@lru_cache(None)
def relation(cols):
    result = np.zeros((35,35),np.uint64)
    for c in cols:
        result |= T[1,V[:,c,None]] & T[2,V[None,:,c]]
    return result & T[0,V]

def outward(L):
    return np.stack(L,axis=2).reshape(35,140)
def inward(L):
    return np.stack(L,axis=1).reshape(140,35)

# Exact states are either an outer color, or (outer color, neighboring
# regular mediator color). Keep the latter until its rim has been tested.
# No compatibility is imposed between different hypothetical colorings.
yp = {35:np.arange(35),140:np.arange(140)//4}
perms = []
for pi in it.permutations(range(3)):
    for pj in it.permutations(range(3,6)):
        perm = tuple(pi)+tuple(pj)+(6,)
        def image(x):
            return sum(1<<perm[j] for j in range(7) if x>>j&1)
        h = [P.index(image(x)) for x in P]
        hm = [reg.index(h[x]) for x in reg]
        perms.append({35:np.array(h),140:np.array([4*h[u]+hm[m]
                                                   for u in range(35) for m in range(4)])})
types = []
seen = set()
for bi,zi in it.product(range(35),repeat=2):
    if (bi,zi) in seen: continue
    seen.update((int(h[35][bi]),int(h[35][zi])) for h in perms)
    stab = [h for h in perms if h[35][bi]==bi and h[35][zi]==zi]
    parts = {}
    for n in (35,140):
        L = {}
        for u in range(n):
            orb = tuple(sorted({int(h[n][u]) for h in stab}))
            L.setdefault(orb,None)
        parts[n] = list(L)
    cost = sum(len(parts[n])*len(parts[m]) for n,m in ((35,140),(140,35),(35,140)))
    types.append((cost,bi,zi,parts))
types.sort(key=lambda t:t[:3])
print("exact transfer; canonical (antipode,first outer color) types",len(types),flush=True)

def setup(pair):
    D = {e:(1,2,3,4) for e in range(30)}
    for i in (1,3,4):
        D[edge(a,X[i])] = (4,)
    D[rim[3]] = (1,)
    ecs = {}
    for i,(q,nearhigh) in zip((0,2),pair):
        near,far = (rim[0],rim[4]) if i==0 else (rim[1],rim[2])
        pn,pf = 4-q+nearhigh,5-q-nearhigh
        D[edge(a,X[i])] = (q,)
        D[near],D[far] = (pn,),(pf,)
        ecs[i] = [relation(tuple(c for c in range(35)
                                 if fits((A&P[c]).bit_count(),q)
                                 and fits(int(V[c,fi]),pn) and fits(int(V[c,m]),pf)))
                  for m in reg]
    matrices = [relation((fi,)),outward(ecs[2]),inward([relation((m,)) for m in reg]),
                outward([relation((m,)) for m in reg]),inward(ecs[0])]
    for M in matrices:
        n,m = M.shape
        assert all(np.array_equal(M,M[np.ix_(h[n],h[m])]) for h in perms)
    R = {}
    for terms,bound in signed:
        r = []
        for e,z in terms:
            if len(D[e])==1: bound -= z*D[e][0]
            else: r.append((e,z))
        r = tuple(sorted(r))
        if sum(max(z*p for p in D[e]) for e,z in r)>bound:
            R[r] = min(R.get(r,bound),bound)
    while True:
        old = D.copy()
        for r,h in R.items():
            low = sum(min(z*p for p in D[e]) for e,z in r)
            if low>h: return None,None,None
            for e,z in r:
                other = low-min(z*p for p in D[e])
                D[e] = tuple(p for p in D[e] if other+z*p<=h)
        if old==D: break
    return D,{r:h for r,h in R.items() if sum(max(z*p for p in D[e]) for e,z in r)>h},matrices

def run(pair,deadline):
    D,R,mats = setup(pair)
    if D is None: return "empty",0
    with Solver(name="g4") as out:
        ids = it.count(1)
        def new(): return next(ids)
        eq = {(e,p):new() for e in D for p in range(1,5)}
        for e in D:
            out.add_clause([eq[e,p] for p in D[e]])
            for p,q in it.combinations(range(1,5),2):
                out.add_clause([-eq[e,p],-eq[e,q]])
        ge = {}
        for e in D:
            for j in (2,3,4):
                g = ge[e,j] = new()
                for p in D[e]: out.add_clause([-eq[e,p],g if p>=j else -g])
        for r,h in R.items():
            for vs in it.product(*(D[e] for e,z in r)):
                if sum(z*j for (e,z),j in zip(r,vs))!=h+1: continue
                out.add_clause([(-ge[e,j] if z==1 else ge[e,j+1]) for (e,z),j in zip(r,vs)
                                if (z==1 and j>min(D[e])) or (z==-1 and j<max(D[e]))])
        more = [eq[e,4] for e in D if len(D[e])>1 and 4 in D[e]]
        nfix = sum(ds==(4,) for ds in D.values())
        if nfix>8 or nfix+len(more)<5: return "empty",0
        top = new()
        for fn,k in [(CardEnc.atleast,max(0,5-nfix)),(CardEnc.atmost,min(len(more),8-nfix))]:
            f = fn(more,bound=k,top_id=top,encoding=1)
            top = max(top,f.nv)
            for cl in f.clauses: out.add_clause(cl)
        ids = it.count(top+1)
        # The degree-four and degree-five cases already have exact (7:3)
        # covers, so the part that still needs a certificate is subcubic.
        for u in G:
            for es in it.combinations([edge(u,v) for v in G[u]],4):
                out.add_clause([-eq[e,4] for e in es])

        def choose(p):
            valid = []
            for i,M in zip(order,mats):
                k = code[tuple(p[e] for e in step[i])]
                valid.append(((M & np.uint64(1<<k))!=0).astype(np.uint8))
            cache = {}
            for ti,(_,bi,zi,_) in enumerate(types):
                if bi not in cache:
                    z = np.diag((3-p[sp[1]]<=V[bi])&(V[bi]<=4-p[sp[1]])).astype(np.uint8)
                    for i,M in zip(order,valid):
                        # Each dot product sums at most 140 binary terms.
                        s = p[sp[(i+1)%5]]
                        r = V[bi,yp[M.shape[1]]]
                        z = ((z@M)!=0).astype(np.uint8)
                        z *= (3-s<=r)&(r<=4-s)
                    cache[bi] = z.diagonal()
                if cache[bi][zi]: return ti
            return None

        @lru_cache(None)
        def pred(es,mask):
            if not mask: return 0
            if mask==(1<<(4**len(es)))-1: return -1
            stride = 4**(len(es)-1)
            H = {p:pred(es[1:],(mask>>((p-1)*stride))&((1<<stride)-1)) for p in D[es[0]]}
            if len(set(H.values()))==1: return next(iter(H.values()))
            g = new()
            for p,h in H.items():
                if h: out.add_clause([-eq[es[0],p],g]+([-h] if h!=-1 else []))
            return g
        def imply(ls,g):
            if 0 not in ls:
                out.add_clause([-h for h in ls if h!=-1]+([g] if g else []))
        def spoke(i,r):
            return pred((sp[i],),sum(1<<(p-1) for p in range(1,5) if fits(r,p)))

        def exclude(ti):
            _,bi,zi,parts = types[ti]
            src = [(zi,)]
            gates = [spoke(1,int(V[bi,zi]))]
            for k,(i,M) in enumerate(zip(order,mats)):
                dst = parts[M.shape[1]] if k<4 else [(zi,)]
                starts = np.cumsum([0]+[len(o) for o in dst[:-1]])
                col = list(it.chain.from_iterable(dst))
                reduced = np.bitwise_or.reduceat(M[np.ix_([o[0] for o in src],col)],starts,axis=1)
                intermediate = [new() if k<4 else 0 for o in dst]
                for si,source in enumerate(gates):
                    if source==0: continue
                    for dj,mask in enumerate(reduced[si]):
                        if mask: imply((source,pred(step[i],int(mask))),intermediate[dj])
                gates = []
                if k<4:
                    for h,o in zip(intermediate,dst):
                        g = new()
                        r = int(V[bi,yp[M.shape[1]][o[0]]])
                        imply((h,spoke((i+1)%5,r)),g)
                        gates.append(g)
                src = dst
        chosen = set()
        while time.monotonic()<deadline:
            out.conf_budget(6000)
            sat = out.solve_limited()
            if sat is None: continue
            if not sat:
                pred.cache_clear()
                return "exact zero",len(chosen)
            model = set(out.get_model())
            p = [next(j for j in D[e] if eq[e,j] in model) for e in range(30)]
            assert 5<=p.count(4)<=8 and all(sum(z*p[e] for e,z in r)<=h for r,h in R.items())
            ti = choose(p)
            if ti is None:
                print("UNRESTRICTED UNSCALED FAILURE; PRICE FRACTIONALLY",
                      "".join(map(str,p)),flush=True)
                return "price",len(chosen)
            assert ti not in chosen
            chosen.add(ti)
            exclude(ti)
        pred.cache_clear()
        return "unfinished",len(chosen)

# Reflection exchanges the two exceptions. Each code is (spoke label,
# 1 if the higher of its two rim labels is next to the shared regular).
jobs = list(it.combinations_with_replacement(it.product((1,2,3),(0,1)),2))
completed,unfinished = [],[]
for job in jobs:
    if time.monotonic()-start>247: break
    t = time.monotonic()
    status,n = run(job,min(start+250,t+12))
    print(job,status,"types",n,"seconds",round(time.monotonic()-t,2),flush=True)
    if status=="price": break
    (unfinished if status=="unfinished" else completed).append(job)
print("exactly discharged unequal/unequal cases",len(completed),"of",len(jobs),
      "unfinished or unattempted",[j for j in jobs if j not in completed],flush=True)
```
