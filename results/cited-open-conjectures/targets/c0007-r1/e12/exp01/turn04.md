```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# s=26, double multiplicities (0,0,2,2,0,1): two disjoint rooted
# 12-sets and one vertex z. In each 12-set z sees exactly one root.
# Retain a possible order of T+z before testing shared crossing edges.
start = monotonic()
V = range(12)
pairs = list(combinations(V, 2))
idx = {p:i for i,p in enumerate(pairs)}
def path(v):
    a,b,c,d,e,f = v
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
cnf = [[-1-idx[p] for p in combinations(t,2)] for t in combinations(V,3)]
cnf += [[1+idx[p] for p in path(t)] for t in combinations(V,6)]
catalogue = []
with Solver(name="cadical195", bootstrap_with=cnf) as sat:
    while sat.solve():
        m = sat.get_model()[:66]
        catalogue.append(sum(1 << (x-1) for x in m if x > 0))
        sat.add_clause([-x for x in m])
assert len(catalogue) == 301

allsets = (1 << 4096)-1
reqs = [(1<<i) for i in V] + [(1<<i)|(1<<j) for i,j in pairs]
contains = {q:sum(1<<m for m in range(4096) if m&q == q) for q in reqs}
tests = []
for r in range(13):
    tests_r = []
    order = list(V)
    order.insert(r,12)
    for old in combinations(V,5):
        seq = sorted((*old,12),key=order.index)
        edges = path(seq)
        test = sum(1<<idx[tuple(sorted((i,j)))] for i,j in edges if 12 not in (i,j))
        q = sum(1<<min(i,j) for i,j in edges if 12 in (i,j))
        tests_r.append((test,q))
    tests.append(tests_r)

def transport(p):
    tab = [0]*4096
    for m in range(1,4096):
        b = m & -m
        tab[m] = tab[m^b] | (1 << p[b.bit_length()-1])
    return tab

reps = []
for red in sorted(catalogue):
    G = nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(pairs[i] for i in bits(red))
    for rep in reps:
        gm = nx.isomorphism.GraphMatcher(G,rep["g"])
        if gm.is_isomorphic():
            p = gm.mapping
            break
    else:
        rep = dict(g=G, red=red, local=set())
        reps.append(rep)
        p = list(V)
    tab = transport(p)
    loc = 0
    for test in tests:
        forbid = {q for mask,q in test if not red&mask}
        acc = allsets
        for q in forbid:
            acc &= ~contains[q]
        loc |= acc
    rep["local"].update(tab[m] for m in bits(loc))
assert len(reps)==5

sides = []
for rep in reps:
    G, red = rep["g"],rep["red"]
    aut = [tuple(f[i] for i in V)
           for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    # Each ordered mask was mapped by one isomorphism. Restore all images.
    local = set(rep["local"])
    for p in aut:
        tab = transport(p)
        local.update(tab[m] for m in rep["local"])
    A = tuple(sum(1<<j for j in G[i]) for i in V)
    eb = 66-red.bit_count()
    for hot in V:
        for cold in G[hot]:
            if len(G[hot])!=5 or len(G[cold])!=5: continue
            if (hot,cold)!=min((p[hot],p[cold]) for p in aut): continue
            stab = [transport(p) for p in aut if (p[hot],p[cold])==(hot,cold)]
            for m in sorted(local):
                q = m.bit_count()
                if not (m>>hot&1) or m>>cold&1 or eb+q>42: continue
                if any(t[m]<m for t in stab): continue
                # Hot singleton vertices can replace the degree-seven hot root.
                defs = tuple(max(0,6+int(bool(A[cold]>>i&1)) -
                                 (11-len(G[i])+(m>>i&1))) for i in V)
                assert defs[hot]==defs[cold]==0
                # Root-cross edges are red. For each red edge in H=T-N_B(z),
                # its endpoints' blue cross-neighbourhood must cover H_other.
                H = 4095^m
                edges = tuple((i,j) for i,j in pairs if H>>i&1 and H>>j&1 and A[i]>>j&1)
                nonroots = H & ~(1<<cold) & ~(1<<hot)
                covers = []
                c = nonroots
                while True:
                    if all((c>>i|c>>j)&1 for i,j in edges):
                        covers.append(c)
                    if c==0:break
                    c=(c-1)&nonroots
                covers.sort(key=int.bit_count)
                minimal = []
                for c in covers:
                    if not any(k&c==k for k in minimal): minimal.append(c)
                if not minimal:continue
                sides.append(dict(red=red,h=hot,c=cold,m=m,e=eb+q,q=q,defs=defs,
                                  H=H,edges=edges,covers=tuple(minimal),adj=A))
print("rooted T+z isomorphism classes; distribution by (internal blue edges, z degree):",
      len(sides), sorted(Counter((s["e"]-s["q"],s["q"]) for s in sides).items()),
      "elapsed",round(monotonic()-start,1),flush=True)

# For each row v of H1 adjacent red to the cold root, its cross-blue
# neighbourhood alone must cover H2. In particular every edge between
# P1=N_H1(cold1) and P2=N_H2(cold2) is forced blue.
for s in sides:
    s["P"] = s["adj"][s["c"]]&s["H"]
    s["tau"] = min(c.bit_count() for c in s["covers"])
    H=s["H"]
    @lru_cache(None)
    def matching(M):
        if not M:return 0
        i=(M&-M).bit_length()-1
        rest=M^(1<<i)
        return max([matching(rest)]+[1+matching(rest^(1<<j))
                                      for j in bits(rest&s["adj"][i])])
    s["nu"]=matching(H)
    s["nu_out"]=matching(H & ~s["P"] & ~(1<<s["c"]))
    matching.cache_clear()

def rowbound(a,b):
    # Disjoint charges: P rows each need a cover; a matching in remaining H
    # needs another cover per edge; all rows outside H still need their deficits.
    t=b["tau"]
    return max(a["nu"]*t,
               sum(max(a["defs"][i],t) for i in bits(a["P"])) +
               max(a["nu_out"]*t,sum(a["defs"][i] for i in bits(a["H"]&~a["P"]))) +
               sum(a["defs"][i] for i in bits(a["m"])))

st=Counter()
jobs=[]
for i,a in enumerate(sides):
    for j in range(i+1):
        b=sides[j]
        if a["q"]+b["q"]<6:continue
        L=90-a["e"]-b["e"]
        if max(sum(a["defs"]),sum(b["defs"]))>L:continue
        st["degree"]+=1
        if max(rowbound(a,b),rowbound(b,a))>L:continue
        st["matching+cover"]+=1
        jobs.append((i,j,L))
print("unordered side pairs passing filters:",dict(st),flush=True)

# Exact cross-edge hitting problem. Blue-cross variables exist only for the
# 10 nonroots on each side. All K5s necessarily use z and a red edge in
# each H. A negative result at <=90 also excludes 89 in this subcase.
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
done=Counter()
sample=None
for i,j,L in jobs:
    if monotonic()-start>235: break
    a,b=sides[i],sides[j]
    pool=IDPool()
    X={(u,v):pool.id((u,v)) for u in V if u not in (a["h"],a["c"])
                               for v in V if v not in (b["h"],b["c"])}
    cls=[[X[u,v] for u in e for v in f if (u,v) in X]
         for e in a["edges"] for f in b["edges"]]
    for u,v in ((u,v) for u in bits(a["P"]) for v in bits(b["P"])):
        cls.append([X[u,v]])
    for side,swap in ((a,False),(b,True)):
        for u,k in enumerate(side["defs"]):
            if k:
                ls=[x for (p,q),x in X.items() if (q if swap else p)==u]
                cls+=CardEnc.atleast(ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses
    cls+=CardEnc.atmost(list(X.values()),bound=L,vpool=pool,encoding=EncType.seqcounter).clauses
    with Solver(name="cadical195",bootstrap_with=cls) as sat:
        sat.conf_budget(3000)
        ans=sat.solve_limited()
        done[str(ans)]+=1
        if ans and sample is None:
            model=set(sat.get_model())
            cross=[p for p,x in X.items() if x in model]
            sample=([(hex(s["red"]),s["h"],s["c"],hex(s["m"])) for s in (a,b)],cross)
print("cross SAT at <=90 (no global AP test yet):",dict(done),
      "unattempted",len(jobs)-sum(done.values()),"sample",sample)
print("Side masks are lex i<j, red, bit 0 first; z masks are blue. Scope: only the two-double-pairs disjoint s=26 profile.")
```
