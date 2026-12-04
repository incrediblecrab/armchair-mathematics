```python
import itertools as it, time
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]

# Remaining branching geometry: the two nonunit spokes are consecutive.
a,b = 0,3
X,Y = [1,5,11,7,8],[2,6,4,10,9]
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
for u in G: visit([u])
signed = [(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(c)),
           9*((f.bit_count()-1)//2))
          for c in cycles for f in range(1,1<<len(c)) if f.bit_count()%2]

A = 7
P = [s for s in range(128) if s.bit_count()==3]
V = np.array([[(u&v).bit_count() for v in P] for u in P])
reg = [i for i,x in enumerate(P) if not x&A]
def fits(r,p): return 3-p<=r<=4-p
walk = [np.eye(35,dtype=bool)]
for _ in range(8): walk.append(walk[-1]@(V==0))
assert all(np.array_equal(walk[2*p]&walk[9-2*p],fits_array)
           for p in range(1,5) for fits_array in [(3-p<=V)&(V<=4-p)])
tri = list(it.product(range(1,5),repeat=3))
code = {t:i for i,t in enumerate(tri)}
T = np.array([[sum(1<<k for k,t in enumerate(tri) if fits(r,t[j]))
               for r in range(4)] for j in range(3)],dtype=np.uint64)
@lru_cache(None)
def relation(cols):
    result = np.zeros((35,35),np.uint64)
    for c in cols:
        result |= T[1,V[:,c,None]] & T[2,V[None,:,c]]
    return result & T[0,V]
def outward(L): return np.stack(L,axis=2).reshape(35,140)
def inward(L): return np.stack(L,axis=1).reshape(140,35)
yp = {35:np.arange(35),140:np.arange(140)//4}
pickC = [next(i for i,c in enumerate(P) if (A&c).bit_count()==r) for r in range(4)]

# Fix the color C at X[0] only up to its overlap with A. For fixed
# (A,C), all steps are independent except that steps 1 and 2 must
# agree on the regular mediator X[2]. Carry its color across that cut.
perms = []
for pi in it.permutations(range(3)):
    for pj in it.permutations(range(3,7)):
        pm = pi+pj
        h = tuple(P.index(sum(1<<pm[j] for j in range(7) if x>>j&1)) for x in P)
        hm = tuple(reg.index(h[x]) for x in reg)
        perms.append({35:h,140:tuple(4*h[u]+hm[j] for u in range(35) for j in range(4))})
types = {}
for ci in pickC:
    group = [h for h in perms if h[35][ci]==ci]
    seen = set(); ls = []
    for bi,zi in it.product(range(35),repeat=2):
        if (bi,zi) in seen: continue
        seen.update((h[35][bi],h[35][zi]) for h in group)
        stab = [h for h in group if h[35][bi]==bi and h[35][zi]==zi]
        parts = {n:list(dict.fromkeys(tuple(sorted({h[n][j] for h in stab}))
                                      for j in range(n))) for n in (35,140)}
        d,f = len(parts[35]),len(parts[140])
        ls.append((f+f*d+2*d*d+d,ci,bi,zi,parts))
    types[ci] = ls

def setup(job):
    (q0,s0),(q1,s1) = job
    D = {e:(1,2,3,4) for e in range(30)}
    for i,x in enumerate(X): D[edge(a,x)] = ((q0,q1)[i],) if i<2 else (4,)
    D[rim[4]],D[rim[1]] = (s0,),(s1,)
    D[rim[2]]=D[rim[3]]=(1,)
    R = {}
    for terms,h in signed:
        r = []
        for e,z in terms:
            if len(D[e])==1: h -= z*D[e][0]
            else: r.append((e,z))
        r = tuple(sorted(r))
        if sum(max(z*p for p in D[e]) for e,z in r)>h:
            R[r] = min(R.get(r,h),h)
    while True:
        old = D.copy()
        for r,h in R.items():
            low = sum(min(z*p for p in D[e]) for e,z in r)
            if low>h: return None
            for e,z in r:
                other = low-min(z*p for p in D[e])
                D[e] = tuple(p for p in D[e] if other+z*p<=h)
        if old==D: break
    R = {r:h for r,h in R.items() if sum(max(z*p for p in D[e]) for e,z in r)>h}
    mats = {}
    for ci in pickC:
        if not fits((A&P[ci]).bit_count(),q0): continue
        cs4 = tuple(c for c in reg if fits(int(V[c,ci]),s0))
        if not cs4: continue
        # The first step also depends on the label t between the exceptions.
        first = {t:outward([relation(tuple(c for c in range(35)
                              if fits((A&P[c]).bit_count(),q1) and fits(int(V[c,ci]),t)
                              and fits(int(V[c,m]),s1))) for m in reg]) for t in D[rim[0]]}
        seq = [first,{0:inward([relation((m,)) for m in reg])},
               {0:relation(tuple(reg))},{0:relation(cs4)},{0:relation((ci,))}]
        mats[ci] = seq
    sigs = sorted(it.chain.from_iterable(types[ci] for ci in mats),key=lambda s:s[:4])
    return D,R,mats,sigs

def run(job,deadline):
    data = setup(job)
    if data is None: return "empty",0
    D,R,mats,sigs = data
    with Solver(name="g4") as out:
        ids = it.count(1)
        def new(): return next(ids)
        eq = {(e,p):new() for e in D for p in range(1,5)}
        for e in D:
            out.add_clause([eq[e,p] for p in D[e]])
            for p,q in it.combinations(range(1,5),2): out.add_clause([-eq[e,p],-eq[e,q]])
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
        # Any split triple of unit spokes means this profile is already
        # covered: degrees four/five, or degree three with nonconsecutive
        # exceptional spokes. Thus only consecutive triples need remain.
        for u in G:
            for ns in it.combinations(G[u],3):
                if sum(G.has_edge(v,w) for v,w in it.combinations(ns,2))==1:
                    out.add_clause([-eq[edge(u,v),4] for v in ns])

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
        def spoke(i,r): return pred((sp[i],),sum(1<<(p-1) for p in range(1,5) if fits(r,p)))
        def choose(p):
            valid,diags = {},{}
            for ti,(_,ci,bi,zi,_) in enumerate(sigs):
                if ci not in valid:
                    valid[ci] = [((Dct[p[rim[0]] if k==0 else 0] &
                                   np.uint64(1<<code[tuple(p[e] for e in step[i])]))!=0
                                ).astype(np.uint8)
                                for k,(i,Dct) in enumerate(zip(order,mats[ci]))]
                if (ci,bi) not in diags:
                    r = V[bi]; s = p[sp[1]]
                    z = np.diag((3-s<=r)&(r<=4-s)).astype(np.uint8)
                    for i,M in zip(order,valid[ci]):
                        s = p[sp[(i+1)%5]]; r = V[bi,yp[M.shape[1]]]
                        z = ((z@M)!=0).astype(np.uint8)
                        z *= (3-s<=r)&(r<=4-s)
                    diags[ci,bi] = z.diagonal()
                if diags[ci,bi][zi]: return ti
            return None
        def exclude(ti):
            _,ci,bi,zi,parts = sigs[ti]
            src = [(zi,)]; gates = [spoke(1,int(V[bi,zi]))]
            for k,(i,dd) in enumerate(zip(order,mats[ci])):
                M = next(iter(dd.values()))
                dst = parts[M.shape[1]] if k<4 else [(zi,)]
                starts = np.cumsum([0]+[len(o) for o in dst[:-1]])
                col = list(it.chain.from_iterable(dst))
                reduced = {t:np.bitwise_or.reduceat(Z[np.ix_([o[0] for o in src],col)],
                                                     starts,axis=1) for t,Z in dd.items()}
                es = ((rim[0],) if k==0 else ())+step[i]
                mid = [new() if k<4 else 0 for o in dst]
                for u,source in enumerate(gates):
                    if source==0: continue
                    for j,target in enumerate(mid):
                        mask = (sum(int(H[u,j])<<(64*(t-1)) for t,H in reduced.items())
                                if k==0 else int(reduced[0][u,j]))
                        if mask: imply((source,pred(es,mask)),target)
                gates = []
                if k<4:
                    for h,o in zip(mid,dst):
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
                print("PRICE FRACTIONALLY: exact unscaled failure","".join(map(str,p)),flush=True)
                return "price",len(chosen)
            assert ti not in chosen
            chosen.add(ti); exclude(ti)
        pred.cache_clear()
        return "unfinished",len(chosen)

# A triangle with labels (4,q,s) forces s in {4-q,5-q}.
# Reflection exchanges the exceptional spokes and their external rims.
local = [(q,s) for q in (1,3,2) for s in (4-q,5-q)]
jobs = list(it.combinations_with_replacement(local,2))
done = []
for j,job in enumerate(jobs):
    if time.monotonic()-start>247: break
    t = time.monotonic()
    status,n = run(job,min(start+250,t+25))
    print("case",j,job,status,"types",n,"seconds",round(time.monotonic()-t,2),flush=True)
    if status=="price": break
    if status!="unfinished": done.append(j)
print("consecutive exceptions: discharged case IDs",done,"remaining",
      [j for j in range(21) if j not in done])
```
