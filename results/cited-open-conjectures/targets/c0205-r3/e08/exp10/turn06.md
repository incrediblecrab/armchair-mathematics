```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

V = range(18)
Z = 18
FULL = (1 << Z) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def setup(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    I = {e:i for i,e in enumerate(E)}
    L = [(x,y) for x in V for y in V if x!=y and set(E[x]) & set(E[y])]
    adj = [sum(1<<y for x,y in L if x==v) for v in V]
    perms = [tuple(I[tuple(sorted((p[x],p[y])))] for x,y in E)
             for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen, colors = set(), []
    for aa in combinations(V,9):
        a = sum(1<<x for x in aa)
        if a in seen: continue
        q0 = sum((adj[x] & (FULL^a)).bit_count() for x in aa)
        if not 3<=q0<=10: continue
        for p in perms:
            b = sum(1<<p[x] for x in aa)
            seen.update((b,FULL^b))
        colors.append((q0,a))
    masks = np.arange(FULL+1,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(FULL+1)),dtype=np.int16)
    bd = np.zeros(FULL+1,dtype=np.int16)
    for x in V:
        b = 1<<x
        bd[b:b*2] = bd[:b] + 4 - 2*pc[masks[:b] & adj[x]]
    cuts = []
    for k in (2,3):
        for ss in combinations(V,k):
            s = sum(1<<x for x in ss)
            live = FULL^s
            us = masks[(masks&s)==0][1:-1]
            twice = bd[us]+bd[live^us]-bd[s]
            for t in us[twice <= (12 if k==2 else 2)]:
                u = int(t); w = live^u
                f = tuple((x,y) for x in bits(u) for y in bits(adj[x]&w))
                if k==2:
                    if f and not any(len({x for x,y in g})==len({y for x,y in g})==len(g)<=5
                                     for i in range(len(f)) for g in [f[:i]+f[i+1:]]):
                        continue
                    ps = [(0,u,w,())]
                else:
                    ps = [(1,u|(1<<Z),w,tuple((Z,y) for y in bits(w))),
                          (2,u,w|(1<<Z),tuple((x,Z) for x in bits(u)))]
                for pos,U,W,contacts in ps:
                    if min(U.bit_count(),W.bit_count())>=2:
                        cuts.append((pos,u,w,f,contacts))
    return E,L,sorted(colors),cuts

def encode(L,cuts,a):
    A = set(bits(a)); B = set(V)-A
    M = [(x,y) for x in sorted(B) for y in sorted(A) if (x,y) not in L]
    p = IDPool()
    d = {e:p.id() for e in L+M+[(x,Z) for x in V]+[(Z,y) for y in V]}
    r = {e:p.id() for e in L+M}
    basic = []
    def amo(xs): basic.extend([[-x,-y] for x,y in combinations(xs,2)])
    for e in L: basic.extend([[d[e],r[e]],[-d[e],-r[e]]])
    for h in (0,1):
        for i in (sorted(B) if h==0 else sorted(A)):
            xs = [lit for e in M if e[h]==i for lit in (d[e],r[e])]
            basic.append(xs); amo(xs)
        for i in V:
            xs = [r[e] for e in r if e[h]==i]
            c = d[i,Z] if h==0 else d[Z,i]
            amo(xs); basic.append([-c]+xs); basic.extend([[-x,c] for x in xs])
    basic.extend(CardEnc.equals([d[x,Z] for x in V],bound=5,vpool=p).clauses)
    ab = [d[x,y] for x,y in L if x in A and y in B]
    heavy = {d[x,y] for x,y in d if x not in A and y not in B}
    original,deleted,present = set(),set(),set()
    for pos,u,w,f,cs in cuts:
        m = [e for e in M if (u>>e[0]) & (w>>e[1]) & 1]
        crossing = frozenset(d[e] for e in (*f,*cs,*m))
        (present if pos else deleted).add(crossing)
        if pos==0 and not f:
            original.add(frozenset(lit for e in m for lit in (d[e],r[e])))
    conv = lambda g: [sorted(t) for t in sorted(g,key=lambda t:(len(t),tuple(sorted(t))))]
    return p,d,r,M,ab,heavy,basic,conv(original),conv(deleted),conv(present)

def gates_for_critical(p,heavy,clauses):
    # A true flag requires that a present heavy arc be alone on a cut.
    cnf,flags,shared,dom = [],{}, {},defaultdict(set)
    for clause in clauses:
        c = frozenset(clause)
        for v in heavy&c:
            rest = c-{v}
            if rest not in shared:
                g = shared[rest] = p.id()
                cnf.extend([[-g,-x] for x in sorted(rest)])
            dom[v].add(shared[rest])
    for v in sorted(dom):
        f = flags[v] = p.id()
        cnf.extend([[-f,v],[-f]+sorted(dom[v])])
    return cnf,flags

def solve(cnf):
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        return set(sol.get_model()) if sol.solve() else None

def validate(D):
    G = nx.DiGraph()
    G.add_nodes_from(range(19)); G.add_edges_from(D)
    assert len(D)==86
    assert Counter((G.in_degree(x),G.out_degree(x)) for x in G)=={(4,5):9,(5,4):9,(5,5):1}
    rows = [sum(1<<y for y in G[x]) for x in G]
    rev = [sum(1<<x for x in G.predecessors(y)) for y in G]
    dels = [sum(1<<x for x in t) for k in range(4) for t in combinations(range(19),k)]
    def reach(row,front,live):
        seen = front
        while front:
            n = 0
            for x in bits(front): n |= row[x]
            front = n & live & ~seen
            seen |= front
        return seen
    full = (1<<19)-1
    for s in dels:
        live = full^s
        assert reach(rows,live&-live,live)==live==reach(rev,live&-live,live)
    bad = []
    for x,y in sorted(D):
        rows[x] ^= 1<<y
        if all(reach(rows,1<<x,full^s)>>y&1 for s in dels if not s&((1<<x)|(1<<y))):
            bad.append((x,y))
        rows[x] ^= 1<<y
    return G,bad

def run():
    start = monotonic()
    for name,G in [('prism',nx.circular_ladder_graph(6)),('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o'))]:
        E,L,colors,cuts = setup(G)
        stats = Counter(); best = None
        for q0,a in colors:
            p,d,r,M,ab,h,base,original,deleted,present = encode(L,cuts,a)
            if name=='prism':
                witness,flags = gates_for_critical(p,h,deleted+present)
            for q in range(max(3,q0-5),min(5,q0)+1):
                cnf = base + CardEnc.equals(ab,bound=q,vpool=p).clauses
                # Earliest failure distinguishes lack of a routing, a cut in
                # the original matched graph, loss of C's connectivity, or a
                # cut with the apex still present.
                if name=='g6':
                    for label,extra in [('routing',[]),('matched not strong 3',original),
                                        ('C not strong 3',deleted),('apex-present cut',present)]:
                        cnf += extra
                        if solve(cnf) is None:
                            stats[q0,q,label] += 1
                            break
                    else: raise AssertionError(('unexpected strong completion',a,q))
                    continue
                cnf += deleted+present+witness
                model = solve(cnf)
                if model is None:
                    stats[q0,q,'infeasible'] += 1
                    continue
                lo,hi = 0,min(len(flags),14+q)
                while lo<hi:
                    mid = (lo+hi+1)//2
                    cand = solve(cnf + CardEnc.atleast(list(flags.values()),bound=mid,vpool=p).clauses)
                    if cand is None: hi = mid-1
                    else: lo,model = mid,cand
                D = {e for e,v in d.items() if v in model}
                actual = set()
                for c in deleted+present:
                    active = [v for v in c if v in model]
                    assert active
                    if len(active)==1 and active[0] in h: actual.add(active[0])
                assert len(actual)==lo
                score = 14+q-lo
                stats[q0,q,'minimum removable = '+str(score)] += 1
                if best is None or score<best[0]:
                    F = sorted(e for e,v in r.items() if v in model)
                    best = (score,a,q,D,F,[e for e in M if e in D or e in F])
        print(name,'orbit counts by (original crossings,remaining crossings,diagnosis):',
              sorted(stats.items()),'elapsed',round(monotonic()-start,1),flush=True)
        if best:
            score,a,q,D,F,M = best
            H,bad = validate(D)
            assert len(bad)==score
            print('optimum',score,'removable;',86-score,'critical; 1160 direct deletion checks; E',E,
                  'A',list(bits(a)),'q',q,'matching',M,'F',F,flush=True)
            print('removable partition: base',[e for e in bad if e in L],
                  'matching',[e for e in bad if e in M],'contacts',[e for e in bad if Z in e],flush=True)
            for x,y in bad:
                if (x,y) not in L: continue
                C = H.subgraph(V).copy()
                C.remove_edge(x,y)
                if nx.has_path(C,x,y):
                    paths = list(nx.node_disjoint_paths(C,x,y))
                    if len(paths)>=4:
                        print('four bypasses not using z for',(x,y),paths[:4],flush=True)
                        break
run()
```
