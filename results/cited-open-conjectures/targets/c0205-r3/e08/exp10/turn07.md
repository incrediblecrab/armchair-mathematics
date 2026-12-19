```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# The graph6 base has no feasible routing. On the prism, determine whether
# the early rejection rule alone suffices: count only retained line arcs
# with four bypasses entirely in C, without using z or any arc in F.
V = range(18)
full = (1 << 18) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def routable(f):
    return len(f)<=5 and len({x for x,y in f})==len(f)==len({y for x,y in f})

def run():
    start = monotonic()
    P = nx.circular_ladder_graph(6)
    E = sorted(tuple(sorted(e)) for e in P.edges())
    I = {e:i for i,e in enumerate(E)}
    L = [(x,y) for x in V for y in V if x!=y and set(E[x])&set(E[y])]
    adj = [sum(1<<y for x,y in L if x==v) for v in V]
    perms = [tuple(I[tuple(sorted((p[x],p[y])))] for x,y in E)
             for p in nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter()]
    colors,seen = [],set()
    for aa in combinations(V,9):
        a = sum(1<<x for x in aa)
        if a in seen: continue
        q0 = sum((adj[x] & (full^a)).bit_count() for x in aa)
        if not 3<=q0<=10: continue
        colors.append((q0,a))
        for p in perms:
            ap = sum(1<<p[x] for x in aa)
            seen.update((ap,full^ap))
    masks = np.arange(full+1,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(full+1)),dtype=np.int16)
    bd = np.zeros(full+1,dtype=np.int16)
    for x in V:
        b = 1<<x
        bd[b:2*b] = bd[:b]+4-2*pc[masks[:b]&adj[x]]
    conn,shores = [],[]
    for k in (2,3):
        for ss in combinations(V,k):
            s = sum(1<<x for x in ss)
            live = full^s
            us = masks[(masks&s)==0][1:-1]
            twice = bd[us]+bd[live^us]-bd[s]
            # With z present every surviving original line arc can be
            # traversed in D-S (possibly via z). Each contact set has size 5.
            if k==3: assert twice.min()>0
            for u0 in us[twice<=(10 if k==2 else 12)]:
                u = int(u0); w = live^u
                if k==3 and min(u.bit_count(),w.bit_count())<2: continue
                f = tuple((x,y) for x in bits(u) for y in bits(adj[x]&w))
                if k==2:
                    if routable(f): conn.append((u,w,f))
                else:
                    es = tuple(e for i,e in enumerate(f) if routable(f[:i]+f[i+1:]))
                    if es: shores.append((u,w,f,es))
    print('prism: admissible zero-crossing cuts in C after two deletions:',
          len(conn),'potential nonsingleton one-crossing cuts in C after three:',
          len(shores),flush=True)
    stats = Counter()
    best = None
    for q0,a in sorted(colors):
        A = set(bits(a)); B = set(V)-A
        M = [(x,y) for x in sorted(B) for y in sorted(A) if (x,y) not in L]
        p = IDPool()
        d = {e:p.id() for e in L+M}
        r = {e:p.id() for e in L+M}
        T = [p.id() for _ in V]; H = [p.id() for _ in V]
        base = []
        def amo(xs): base.extend([[-x,-y] for x,y in combinations(xs,2)])
        for e in L: base.extend([[d[e],r[e]],[-d[e],-r[e]]])
        for h in (0,1):
            for i in (sorted(B) if h==0 else sorted(A)):
                xs = [lit for e in M if e[h]==i for lit in (d[e],r[e])]
                base.append(xs); amo(xs)
            for i in V:
                xs = [r[e] for e in r if e[h]==i]
                c = T[i] if h==0 else H[i]
                amo(xs); base.append([-c]+xs); base.extend([[-x,c] for x in xs])
        base.extend(CardEnc.equals(T,bound=5,vpool=p).clauses)
        def mx(u,w):
            return [d[x,y] for x,y in M if (u>>x)&(w>>y)&1]
        for u,w,f in conn: base.append([d[e] for e in f]+mx(u,w))
        ab = {e for e in L if e[0] in A and e[1] in B}
        ba = {e for e in L if e[0] in B and e[1] in A}
        candidates = []
        for u,w,f,es in shores:
            good = [e for e in es if e in ba]
            if not good: continue
            nab = sum(e in ab for e in f)
            nonab = len(f)-1-nab
            if nonab>5-max(0,q0-5): continue
            crossing = frozenset([d[e] for e in f]+mx(u,w))
            candidates.append((nab,nonab,good,crossing))
        for q in range(max(3,q0-5),min(5,q0)+1):
            if monotonic()-start>242:
                print('budget stop; completed intervals:',sorted(stats.items()),flush=True)
                return
            cnf = base + CardEnc.equals([d[e] for e in sorted(ab)],bound=q,vpool=p).clauses
            dom = defaultdict(set); shared = {}
            for nab,nonab,es,crossing in candidates:
                if nab>q0-q or nonab>5-(q0-q): continue
                for e in es:
                    rest = crossing-{d[e]}
                    if rest not in shared:
                        g = shared[rest] = p.id()
                        cnf.extend([[-g,-v] for v in sorted(rest)])
                    dom[e].add(shared[rest])
            bad = []
            for x,y in sorted(ba):
                b = p.id(); bad.append(b)
                # If x lost an outgoing arc or y lost an incoming one, the
                # corresponding singleton shore separates in C-xy with <=3.
                cnf.append([b,-d[x,y],T[x],H[y]]+sorted(dom[x,y]))
            with ITotalizer(lits=bad,ubound=len(bad),top_id=p.top) as tot:
                cnf.extend(tot.cnf.clauses); rhs = list(tot.rhs)
                p.occupy(p.top+1,tot.top_id)
            lo,hi = 0,q0+1
            def record(model):
                nonlocal best
                C = nx.DiGraph()
                C.add_nodes_from(V); C.add_edges_from(e for e,v in d.items() if v in model)
                passed = []
                for x,y in sorted(ba):
                    if not C.has_edge(x,y): continue
                    C.remove_edge(x,y)
                    paths = list(nx.node_disjoint_paths(C,x,y))
                    C.add_edge(x,y)
                    if len(paths)>=4: passed.append(((x,y),paths[:4]))
                if best is None or len(passed)<best:
                    best = len(passed)
                    F = sorted(e for e,v in r.items() if v in model)
                    print('attained',best,'retained line arcs with four old bypasses; q0,q',q0,q,
                          'A',sorted(A),'matching',[e for e in M if e in F or C.has_edge(*e)],
                          'F',F,'arcs',[e for e,_ in passed],
                          'first path certificate',passed[:1],flush=True)
                return len(passed)
            with Solver(name='g4',bootstrap_with=cnf) as sol:
                # The cutoff is only for optimization; never count a timeout
                # as an exclusion. Start by testing whether the screen can fail.
                todo = [0,q0]
                while lo<hi:
                    b = todo.pop(0) if todo else (lo+hi-1)//2
                    if b<lo or b>=hi: continue
                    sol.conf_budget(3500)
                    ok = sol.solve_limited(assumptions=[] if b==q0 else [-rhs[b]])
                    if ok is None: break
                    if not ok: lo = b+1
                    else:
                        val = record(set(sol.get_model()))
                        assert lo<=val<=b
                        hi = val
            stats[q0,q,lo,hi] += 1
            print('interval',q0,q,a,lo,hi,'elapsed',round(monotonic()-start,1),flush=True)
    print('orbit histogram (q0,q,lower,upper); q0+1 denotes infeasible:',
          sorted(stats.items()),flush=True)
run()
```
