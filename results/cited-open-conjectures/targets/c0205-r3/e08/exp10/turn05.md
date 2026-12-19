```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Measure the obstruction: minimize the number of removable retained line-graph
# arcs, subject to strong 4-connectivity, over all matchings and five-arc routings.
V = range(18)
Z = 18
FULL = (1 << 18) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def setup(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    I = {e:i for i,e in enumerate(E)}
    L = [(x,y) for x in V for y in V if x != y and set(E[x]) & set(E[y])]
    adj = [sum(1 << y for x,y in L if x == i) for i in V]
    perms = [tuple(I[tuple(sorted((p[x],p[y])))] for x,y in E)
             for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen, colors = set(), []
    for aa in combinations(V,9):
        a = sum(1 << x for x in aa)
        if a in seen: continue
        q0 = sum((adj[x] & (FULL ^ a)).bit_count() for x in aa)
        if not 3 <= q0 <= 10: continue
        for p in perms:
            ap = sum(1 << p[x] for x in aa)
            seen.update((ap,FULL ^ ap))
        colors.append((q0,a))
    masks = np.arange(FULL+1,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(FULL+1)),dtype=np.int16)
    bd = np.zeros(FULL+1,dtype=np.int16)
    for x in V:
        b = 1 << x
        bd[b:2*b] = bd[:b] + 4 - 2*pc[masks[:b] & adj[x]]
    cuts = []
    for k in (2,3):
        for ss in combinations(V,k):
            s = sum(1 << x for x in ss)
            live = FULL ^ s
            us = masks[(masks & s)==0][1:-1]
            twice = bd[us]+bd[live^us]-bd[s]
            for u0 in us[twice <= (12 if k==2 else 2)]:
                u = int(u0); w = live^u
                f = tuple((x,y) for x in bits(u) for y in bits(adj[x]&w))
                if k==2:
                    if f and not any(len({x for x,y in g})==len({y for x,y in g})==len(g)<=5
                                     for i in range(len(f)) for g in [f[:i]+f[i+1:]]):
                        continue
                    ps = [(u,w,())]
                else:
                    ps = [(u|(1<<Z),w,tuple((Z,y) for y in bits(w))),
                          (u,w|(1<<Z),tuple((x,Z) for x in bits(u)))]
                for U,W,contacts in ps:
                    if min(U.bit_count(),W.bit_count()) >= 2:
                        cuts.append((u,w,f,contacts))
    return E,L,sorted(colors),cuts

def encode(L,cuts,q0,a):
    A = set(bits(a)); B = set(V)-A
    M = [(x,y) for x in sorted(B) for y in sorted(A) if (x,y) not in L]
    p = IDPool()
    d = {e:p.id() for e in L+M+[(x,Z) for x in V]+[(Z,y) for y in V]}
    r = {e:p.id() for e in L+M}
    cnf = []
    def amo(xs): cnf.extend([[-x,-y] for x,y in combinations(xs,2)])
    def interval(xs,lo,hi):
        if lo: cnf.extend(CardEnc.atleast(xs,bound=lo,vpool=p).clauses)
        if hi<len(xs): cnf.extend(CardEnc.atmost(xs,bound=hi,vpool=p).clauses)
    for e in L: cnf.extend([[d[e],r[e]],[-d[e],-r[e]]])
    for h in (0,1):
        for i in (sorted(B) if h==0 else sorted(A)):
            xs = [lit for e in M if e[h]==i for lit in (d[e],r[e])]
            cnf.append(xs); amo(xs)
        for i in V:
            xs = [r[e] for e in r if e[h]==i]
            c = d[i,Z] if h==0 else d[Z,i]
            amo(xs); cnf.append([-c]+xs); cnf.extend([[-x,c] for x in xs])
    interval([d[x,Z] for x in V],5,5)
    ab = [d[x,y] for x,y in L if x in A and y in B]
    interval(ab,3,min(5,q0))
    ba = {d[x,y] for x,y in L if x in B and y in A}
    assert len(ba)==len(ab)==q0
    crossings = set()
    for u,w,f,contacts in cuts:
        opt = [d[x,y] for x,y in M if (u>>x)&(w>>y)&1]
        crossings.add(frozenset(opt+[d[e] for e in f+contacts]))
    gates = {}; dom = defaultdict(list); cutmasks = []
    for t in sorted(crossings,key=lambda t:(len(t),tuple(sorted(t)))):
        cnf.append(sorted(t))
        cutmasks.append(sum(1<<v for v in t))
        for v in ba & t:
            rest = t-{v}
            if rest not in gates:
                gates[rest] = p.id()
                cnf.extend([[-gates[rest],-x] for x in sorted(rest)])
            dom[v].append(gates[rest])
    bad = []
    for v in sorted(ba):
        b = p.id(); bad.append(b); cnf.append([b,-v]+dom[v])
    with ITotalizer(lits=bad,ubound=len(bad),top_id=p.top) as tot:
        cnf.extend(tot.cnf.clauses); rhs = list(tot.rhs)
    heavy = {d[x,y] for x,y in d if x not in A and y not in B}
    return cnf,rhs,cutmasks,ba,heavy,d,r,M

def direct(D,L):
    G = nx.DiGraph()
    G.add_nodes_from(range(19)); G.add_edges_from(D)
    pairs = Counter((G.in_degree(x),G.out_degree(x)) for x in G)
    rows = [sum(1<<y for y in G[x]) for x in G]
    rev = [sum(1<<y for y in G.predecessors(x)) for x in G]
    dels = [sum(1<<x for x in t) for k in range(4) for t in combinations(range(19),k)]
    allv = (1<<19)-1
    def reach(row,front,live):
        seen = front
        while front:
            u = 0
            for x in bits(front): u |= row[x]
            front = u&live&~seen
            seen |= front
        return seen
    for s in dels:
        live = allv^s; root = live&-live
        assert reach(rows,root,live)==live==reach(rev,root,live)
    removable = []
    for x,y in sorted(D):
        rows[x] ^= 1<<y
        if all(reach(rows,1<<x,allv^s)>>y&1 for s in dels if not s&((1<<x)|(1<<y))):
            removable.append((x,y))
        rows[x] ^= 1<<y
    old = [e for e in removable if e in L]
    x,y = old[0]
    G.remove_edge(x,y)
    C = G.subgraph(range(18))
    paths = list(nx.node_disjoint_paths(G,x,y))[:4]
    assert len(paths)==4
    oldpaths = list(nx.node_disjoint_paths(C,x,y)) if nx.has_path(C,x,y) else []
    print('direct certificate: deletion tests',len(dels),'degree pairs (in,out)',sorted(pairs.items()),
          'critical',len(D)-len(removable),'/',len(D),'removable base',old,
          'removable matching',[e for e in removable if e not in L and Z not in e],
          'removable contacts',[e for e in removable if Z in e],
          'four bypasses of', (x,y), paths,'maximum bypasses avoiding z',len(oldpaths),flush=True)
    return len(old),len(removable)

def run():
    start = monotonic()
    for name,G in [('prism',nx.circular_ladder_graph(6)),('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o'))]:
        E,L,colors,cuts = setup(G)
        stats = Counter(); best = None; bestkey = (100,100)
        for idx,(q0,a) in enumerate(colors):
            if monotonic()-start>252:
                print(name,'stopped before orbit',idx,'of',len(colors),flush=True); break
            cnf,rhs,cm,ba,heavy,d,r,M = encode(L,cuts,q0,a)
            lo,hi = 0,q0+1
            def decode(model):
                present = set(model)
                act = sum(1<<v for v in d.values() if v in present)
                critical = 0
                for c in cm:
                    t = c&act
                    assert t
                    if t&(t-1)==0: critical |= t
                return (sum(v in present and not (critical>>v&1) for v in ba),
                        sum(v in present and not (critical>>v&1) for v in heavy))
            with Solver(name='g4',bootstrap_with=cnf) as sol:
                while lo<hi:
                    b = q0 if hi==q0+1 else (lo+hi-1)//2
                    sol.conf_budget(2500)
                    ok = sol.solve_limited(assumptions=[] if b==q0 else [-rhs[b]])
                    if ok is None: break
                    if not ok:
                        lo = b+1
                        if b==q0: break
                        continue
                    model = set(sol.get_model())
                    key = decode(model)
                    assert key[0]<=b and key[0]>=lo
                    hi = key[0]
                    if key<bestkey:
                        bestkey = key
                        D = {e for e,v in d.items() if v in model}
                        F = sorted(e for e,v in r.items() if v in model)
                        best = (q0,a,D,F,sorted(e for e in M if e in D or e in F))
            stats[q0,lo,hi] += 1
            if idx%10==9: print(name,idx+1,'orbits',round(monotonic()-start,1),'s',flush=True)
        print(name,'per-orbit attainable minimum base removals (q0,lower,upper):count;',
              'q0+1 means infeasible if both bounds equal it:',sorted(stats.items()),flush=True)
        if best:
            q0,a,D,F,M = best
            print(name,'best witnessed (base removable,total removable)',bestkey,'q0',q0,
                  'line IDs',E,'A',list(bits(a)),'matching',M,'F',F,flush=True)
            assert direct(D,L)==bestkey
run()
```
