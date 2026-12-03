```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="five-route-"))
src = r'''
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

Z = 18
FULL = (1 << Z) - 1
def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def setup(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    tri = [sum(1<<i for i,e in enumerate(E) if x in e) for x in G]
    base = [(i,j) for i,e in enumerate(E) for j,f in enumerate(E)
            if i != j and set(e) & set(f)]
    assert len(base) == 72
    index = {e:i for i,e in enumerate(E)}
    autos = [tuple(index[tuple(sorted((p[x],p[y])))] for x,y in E)
             for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen, colors = set(), []
    for aa in combinations(range(Z),9):
        a = sum(1<<i for i in aa)
        if a in seen: continue
        q0 = sum(bool(a>>i&1) and not (a>>j&1) for i,j in base)
        if not 3 <= q0 <= 10: continue
        for p in autos:
            t = sum(1<<p[i] for i in aa)
            seen.update((t,FULL^t))
        colors.append((q0,a))
    cuts = []
    for k in (2,3):
        for ss in combinations(range(Z),k):
            s = sum(1<<i for i in ss)
            live = FULL^s
            intact = [t for t in tri if not t&s]
            shores = set()
            # With z deleted and at most one crossing, at most one intact
            # base triangle can split: two arcs of a split triangle share
            # a tail or a head, and hence cannot both have been rerouted.
            for omit in (range(len(intact)) if k==2 and intact else [-1]):
                comps = [1<<i for i in ids(live)]
                for h,t in enumerate(intact):
                    if h == omit: continue
                    new = []
                    for c in comps:
                        if c&t: t |= c
                        else: new.append(c)
                    comps = new+[t]
                us = [0]
                for c in comps: us += [u|c for u in us]
                shores.update(us)
            for u in sorted(shores-{0,live}):
                w = live^u
                f = tuple((i,j) for i,j in base if u>>i&1 and w>>j&1)
                if k==2:
                    if len(f)>6: continue
                    def routable(f):
                        return (len(f)<=5 and len({i for i,j in f})==len(f)
                                and len({j for i,j in f})==len(f))
                    if f and not any(routable(f[:i]+f[i+1:]) for i in range(len(f))):
                        continue
                    placements = [0]
                else:
                    # Each old crossing gives a distinct crossing even if
                    # lifted via z, since routed tails and heads are distinct.
                    if len(f)>1: continue
                    placements = [1,2]
                for pos in placements: # 0 deleted, 1 tail shore, 2 head shore
                    v = u | ((1<<Z) if pos==1 else 0)
                    t = w | ((1<<Z) if pos==2 else 0)
                    if min(v.bit_count(),t.bit_count()) >= 2:
                        cuts.append((pos,v,t,f))
    return E,base,sorted(colors,reverse=True),cuts

def instance(base,cuts,q0,a):
    A = set(ids(a)); B = set(range(Z))-A
    X = set(base)
    M = sorted((i,j) for i in B for j in A if (i,j) not in X)
    old = base+M
    p = IDPool()
    d = {e:p.id() for e in old+[(i,Z) for i in range(Z)]+[(Z,i) for i in range(Z)]}
    r = {e:p.id() for e in old}
    cnf = []
    def amo(xs): cnf.extend([[-x,-y] for x,y in combinations(xs,2)])
    def card(xs,lo,hi):
        if lo>0: cnf.extend(CardEnc.atleast(xs,bound=lo,vpool=p).clauses)
        if hi<len(xs): cnf.extend(CardEnc.atmost(xs,bound=hi,vpool=p).clauses)
    for e in base:
        cnf.extend([[d[e],r[e]],[-d[e],-r[e]]])
    for h in (0,1):
        for i in range(Z):
            es = [e for e in M if e[h]==i]
            if es or i in (B if h==0 else A):
                vs = [v for e in es for v in (r[e],d[e])]
                cnf.append(vs); amo(vs)
            rr = [r[e] for e in old if e[h]==i]
            contact = d[i,Z] if h==0 else d[Z,i]
            amo(rr)
            cnf.append([-contact]+rr)
            cnf.extend([[contact,-v] for v in rr])
    card([d[i,Z] for i in range(Z)],5,5)
    ab = {e for e in base if e[0] in A and e[1] in B}
    assert len(ab)==q0
    card([r[e] for e in sorted(ab)],max(0,q0-5),min(5,q0-3))
    heavy = {e for e in d if e[0] not in A and e[1] not in B}
    domains = defaultdict(set)
    conn = set()
    for pos,u,w,cross in cuts:
        opt = [e for e in M if u>>e[0]&1 and w>>e[1]&1]
        contacts = ([(Z,i) for i in ids(w)] if pos==1 else
                    [(i,Z) for i in ids(u)] if pos==2 else [])
        allcross = cross+tuple(opt)+tuple(contacts)
        vs = frozenset(d[e] for e in allcross)
        conn.add(vs)
        for e in allcross:
            if e not in heavy: continue
            if pos and cross:
                x,y = cross[0]
                if e!=(x,y) and e!=((Z,y) if pos==1 else (x,Z)): continue
            req = [f for f in cross if f!=e]
            if len(req)>5 or len({x for x,y in req})<len(req) or len({y for x,y in req})<len(req):
                continue
            nab = sum(f in ab for f in req)
            if nab>q0-3 or len(req)-nab>5-max(0,q0-5): continue
            domains[e].add(vs-{d[e]})
    cnf.extend([list(vs) for vs in conn])
    gates = {}
    for e in sorted(heavy):
        opts = []
        for vs in sorted(domains[e],key=lambda t:(len(t),tuple(sorted(t)))):
            if vs not in gates:
                g = gates[vs] = p.id()
                cnf.extend([[-g,-v] for v in vs])
            opts.append(gates[vs])
        cnf.append([-d[e]]+opts)
    return cnf,d,r,M

def verify(D):
    rows = [sum(1<<v for x,v in D if x==u) for u in range(Z+1)]
    rev = [sum(1<<v for v,x in D if x==u) for u in range(Z+1)]
    assert all(min(i.bit_count(),o.bit_count())>=4 and
               max(i.bit_count(),o.bit_count())>4 for i,o in zip(rows,rev))
    full = (1<<(Z+1))-1
    deletions = [sum(1<<i for i in t) for k in range(4) for t in combinations(range(Z+1),k)]
    def reach(g,b,live):
        seen = front = b
        while front:
            t = 0
            for i in ids(front): t |= g[i]
            front = t&live&~seen
            seen |= front
        return seen
    for s in deletions:
        live = full^s
        b = live&-live
        assert reach(rows,b,live)==live==reach(rev,b,live)
    witnesses = []
    for x,y in sorted(D):
        rows[x] ^= 1<<y
        for s in deletions:
            if s & ((1<<x)|(1<<y)): continue
            u = reach(rows,1<<x,full^s)
            if not u>>y&1:
                witnesses.append((x,y,s,u)); break
        else: raise AssertionError(('removable',x,y))
        rows[x] ^= 1<<y
    return witnesses

def scan(budget=3000, seconds=241):
    start = monotonic()
    bases = [('prism',nx.circular_ladder_graph(6)),('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o'))]
    if nx.is_isomorphic(bases[0][1],bases[1][1]): bases.pop()
    for name,G in bases:
        E,base,colors,cuts = setup(G)
        print(name,'cut pool by z placement',sorted(Counter(c[0] for c in cuts).items()),flush=True)
        result = Counter(); unknown = []
        for idx,(q0,a) in enumerate(colors):
            if monotonic()-start > seconds:
                print('TIME; next',name,idx,'of',len(colors),flush=True); break
            cnf,d,r,M = instance(base,cuts,q0,a)
            with Solver(name='g4',bootstrap_with=cnf) as solver:
                solver.conf_budget(budget)
                ok = solver.solve_limited()
                result[q0,str(ok)] += 1
                if ok is None: unknown.append((idx,q0,a))
                if ok:
                    model = set(solver.get_model())
                    D = {e for e,v in d.items() if v in model}
                    F = sorted(e for e,v in r.items() if v in model)
                    matching = sorted(e for e in M if e in D or e in F)
                    print('SAT',name,'E',E,'A',sorted(ids(a)),'M',matching,'F',F,flush=True)
                    print('witness (tail,head,S mask,U mask)',verify(D),flush=True)
                    return
            if idx%10==9: print(name,idx+1,sorted(result.items()),flush=True)
        print(name,'result',sorted(result.items()),'unresolved',unknown,flush=True)
'''
(work/"search.py").write_text(src)
print("Reusable search:",work/"search.py",flush=True)
scope = {}
exec(src,scope)
scope["scan"]()
```
