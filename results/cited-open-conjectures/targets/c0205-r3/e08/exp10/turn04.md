```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

Z = 18
FULL = (1 << Z) - 1
V = range(Z)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def prepare(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    I = {e:i for i,e in enumerate(E)}
    L = [(x,y) for x in V for y in V if x != y and set(E[x]) & set(E[y])]
    assert len(E) == 18 and len(L) == 72
    adj = [sum(1 << y for x,y in L if x == v) for v in V]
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
        colors.append((a,q0))

    # Exhaust all old tail shores. For the undirected line graph,
    # 2|E(U,W)| = boundary(U) + boundary(W) - boundary(S).
    masks = np.arange(FULL+1,dtype=np.int32)
    pop = np.fromiter((i.bit_count() for i in range(FULL+1)),dtype=np.int16)
    boundary = np.zeros(FULL+1,dtype=np.int16)
    for x in V:
        b = 1 << x
        boundary[b:2*b] = boundary[:b] + 4 - 2*pop[masks[:b] & adj[x]]
    cuts, examined = [], 0
    for k in (2,3):
        for ss in combinations(V,k):
            s = sum(1 << x for x in ss)
            live = FULL ^ s
            us = masks[(masks & s) == 0][1:-1]
            examined += len(us)
            twice = boundary[us] + boundary[live ^ us] - boundary[s]
            for u0 in us[twice <= (12 if k == 2 else 2)]:
                u = int(u0); w = live ^ u
                f = tuple((x,y) for x in bits(u) for y in bits(adj[x] & w))
                if k == 2:
                    if f and not any(routeable(f[:i]+f[i+1:]) for i in range(len(f))):
                        continue
                    placements = [(0,u,w)]
                else:
                    placements = [(1,u | (1 << Z),w),(2,u,w | (1 << Z))]
                for pos,U,W in placements:
                    if min(U.bit_count(),W.bit_count()) >= 2:
                        cuts.append((pos,U,W,f))
    return E,L,colors,cuts,examined

def routeable(f):
    return len({x for x,y in f}) == len(f) == len({y for x,y in f}) and len(f) <= 5

def encode(L, cuts, a, q0):
    A = set(bits(a)); B = set(V)-A
    M = [(x,y) for x in sorted(B) for y in sorted(A) if (x,y) not in L]
    old = L + M
    new = [(x,Z) for x in V] + [(Z,y) for y in V]
    p = IDPool()
    d = {e:p.id() for e in old+new}
    r = {e:p.id() for e in old}
    cnf = []
    def amo(xs):
        cnf.extend([[-x,-y] for x,y in combinations(xs,2)])
    def interval(xs,lo,hi):
        if lo > 0: cnf.extend(CardEnc.atleast(xs,bound=lo,vpool=p).clauses)
        if hi < len(xs): cnf.extend(CardEnc.atmost(xs,bound=hi,vpool=p).clauses)
    for e in L:
        cnf += [[d[e],r[e]],[-d[e],-r[e]]]
    for side in (0,1):
        for v in (sorted(B) if side == 0 else sorted(A)):
            xs = [lit for e in M if e[side]==v for lit in (d[e],r[e])]
            cnf.append(xs); amo(xs)
        for v in V:
            xs = [r[e] for e in old if e[side]==v]
            c = d[v,Z] if side == 0 else d[Z,v]
            amo(xs)
            cnf.append([-c]+xs)
            cnf.extend([[-x,c] for x in xs])
    interval([d[x,Z] for x in V],5,5)
    ab = {e for e in L if e[0] in A and e[1] in B}
    assert len(ab) == q0
    interval([d[e] for e in sorted(ab)],3,min(5,q0))
    heavy = {e for e in d if e[0] not in A and e[1] not in B}
    domains = defaultdict(set)
    conn = set()
    for pos,u,w,f in cuts:
        others = [e for e in M if (u >> e[0]) & (w >> e[1]) & 1]
        if pos == 1: others.extend((Z,y) for y in bits(w))
        if pos == 2: others.extend((x,Z) for x in bits(u))
        crossing = f + tuple(others)
        lits = frozenset(d[e] for e in crossing)
        conn.add(lits)
        for e in crossing:
            if e not in heavy: continue
            req = tuple(g for g in f if g != e)
            if not routeable(req): continue
            nab = sum(g in ab for g in req)
            if nab > q0-3 or len(req)-nab > 5-max(0,q0-5): continue
            if pos and f:
                # The actual crossing contributed by f[0], rerouted or not.
                x,y = f[0]
                if e not in ((x,y), (Z,y) if pos == 1 else (x,Z)): continue
            domains[e].add(lits - {d[e]})
    cnf.extend([sorted(t) for t in sorted(conn,key=lambda t:(len(t),tuple(sorted(t))))])
    gates, obligation = {}, [[],[],[]]
    for e in sorted(heavy):
        opts = []
        for t in sorted(domains[e],key=lambda t:(len(t),tuple(sorted(t)))):
            if t not in gates:
                gates[t] = p.id()
                cnf.extend([[-gates[t],-x] for x in sorted(t)])
            opts.append(gates[t])
        obligation[0 if e in L else 1 if e in M else 2].append([-d[e]]+opts)
    return cnf,obligation,d,r,M

def rup(cnf, proof):
    # Independent engine; no SAT search. Retaining deleted clauses is sound.
    count = 0
    with Solver(name='m22') as up:
        if up.append_formula(cnf,no_return=False) is False:
            return 0
        for line in list(proof)+['0']:
            if line.startswith('d '): continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok,_ = up.propagate(assumptions=[-x for x in c])
            assert not ok, ('proof addition not unit-refuted',c)
            count += 1
            if not c or up.add_clause(c,no_return=False) is False: return count
    raise AssertionError('missing refutation')

def direct_check(D):
    G = nx.DiGraph()
    G.add_nodes_from(range(19)); G.add_edges_from(D)
    tests = [t for k in range(4) for t in combinations(range(19),k)]
    assert all(min(G.in_degree(x),G.out_degree(x))>=4 and
               max(G.in_degree(x),G.out_degree(x))>4 for x in G)
    def remaining(t):
        return G.subgraph(set(G)-set(t))
    assert all(nx.is_strongly_connected(remaining(t)) for t in tests)
    cert = []
    for x,y in sorted(D):
        G.remove_edge(x,y)
        for t in tests:
            if x in t or y in t: continue
            U = {x} | nx.descendants(remaining(t),x)
            if y not in U:
                cert.append((x,y,t,sorted(U))); break
        else: raise AssertionError(('removable',x,y))
        G.add_edge(x,y)
    return cert

def run():
    start = monotonic()
    bases = [('prism',nx.circular_ladder_graph(6)),('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o'))]
    if nx.is_isomorphic(bases[0][1],bases[1][1]): bases.pop()
    for name,G in bases:
        E,L,colors,cuts,examined = prepare(G)
        print(name,'raw old shores',examined,'cut counts by z position',
              sorted(Counter(pos for pos,*_ in cuts).items()),flush=True)
        counts,steps,timeouts = Counter(),Counter(),Counter()
        for idx,(a,q0) in enumerate(colors):
            cnf,ob,d,r,M = encode(L,cuts,a,q0)
            for level in range(3):  # old base, then also matching, then also z contacts
                cnf.extend(ob[level])
                with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as sol:
                    if level<2:
                        sol.conf_budget(600)
                        ok = sol.solve_limited()
                    else:
                        ok = sol.solve()
                    if ok is None: timeouts[level] += 1; continue
                    if not ok:
                        n = rup(cnf,sol.get_proof() or [])
                        counts[q0,level] += 1
                        steps[level] += n
                        break
                    if level==2:
                        model = set(sol.get_model())
                        D = {e for e,v in d.items() if v in model}
                        F = sorted(e for e,v in r.items() if v in model)
                        print('SAT',name,'edges',E,'A',sorted(bits(a)),
                              'matching',sorted(e for e in M if e in F or e in D),'F',F,flush=True)
                        print('direct certificates',direct_check(D),flush=True)
                        return
            if idx%10==9:
                print(name,'orbits completed',idx+1,'elapsed',round(monotonic()-start,1),flush=True)
        assert sum(counts.values())==len(colors)
        print(name,'certified UNSAT by (q0,first verified level)',sorted(counts.items()),
              'RUP additions until unit conflict',sorted(steps.items()),
              'intermediate timeouts',sorted(timeouts.items()),flush=True)
run()
```
