```python
from collections import Counter
from itertools import combinations as C
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
deadline = start + 254
masks = [int(x, 16) for x in """
fffbe80190180a024078620190802401300130894300d0c401240004720c4e70024870011cd
fffbe80190180a02407862019080240130013083430250c401240004720c4e70024870011cd
fffbe80190180a024078620190802401300130834300d0c40124000472244e70024870011cd
fffbe80190180a024078320310802401300130894300d0c401240004720c4e70024870011cd
""".split()]
pairs25 = list(C(range(25), 2))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def rows(n, edges):
    B = [0]*n
    for a,b in edges:
        B[a] |= 1<<b
        B[b] |= 1<<a
    return B

def counts(B, order):
    red = sum(all(not (B[i]>>j&1) for i,j in C(S,2)) for S in C(order,5))
    ap = sum(bool((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1)
             for a,b,c,d,e,f in C(order,6))
    return red, ap

def tournament(n):
    P = list(C(range(n),2))
    t = {p:i+1 for i,p in enumerate(P)}
    def lt(i,j):
        return t[i,j] if i<j else -t[j,i]
    F = []
    for i,j,k in C(range(n),3):
        F.extend(([-lt(i,j),-lt(j,k),lt(i,k)], [lt(i,j),lt(j,k),-lt(i,k)]))
    return t,lt,F

def bounded(s, assumptions, seconds, conflicts=-1):
    seconds = min(seconds, deadline-monotonic())
    if seconds <= 0:
        return None
    s.conf_budget(conflicts)
    timer = Timer(seconds, s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(assumptions=assumptions, expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

class Order:
    # P[k,i,j]: a nested alternating partial path of k blue edges
    # ending in the directed edge i<j. The next step moves just one
    # endpoint strictly inward. The fifth edge is forbidden.
    def __init__(self,n,edges,solver="g4"):
        self.n = n
        self.E = sorted(edges)
        self.t,lt,self.F = tournament(n)
        top = len(self.t)
        self.sel = {}
        P = {}
        for a,b in self.E:
            top += 1
            w = self.sel[a,b] = top
            for i,j in ((a,b),(b,a)):
                for k in range(1,5):
                    top += 1
                    P[k,i,j] = top
                u = P[1,i,j]
                self.F.extend(([-w,-lt(i,j),u],[-u,w],[-u,lt(i,j)]))
                for k in range(2,5):
                    self.F.append([-P[k,i,j],u])
        B = rows(n,self.E)
        for a,b in self.E:
            for i,j in ((a,b),(b,a)):
                edge = P[1,i,j]
                for x in bits(B[j] & ~(1<<i)):
                    for k in (2,4):
                        self.F.append([-P[k-1,x,j],-lt(x,i),-edge,P[k,i,j]])
                for y in bits(B[i] & ~(1<<j)):
                    self.F.extend(([-P[2,i,y],-lt(j,y),-edge,P[3,i,j]],
                                   [-P[4,i,y],-lt(j,y),-edge]))
        self.s = Solver(name=solver,bootstrap_with=self.F)
        self.rev = {v:k for k,v in self.sel.items()}

    def query(self,edges,sec,conf=-1):
        ids = [self.sel[p] for p in sorted(edges)]
        ans = bounded(self.s,ids,sec,conf)
        if ans is False:
            return False, set(self.rev[x] for x in self.s.get_core())
        if ans is not True:
            return None,None
        yes = {x for x in self.s.get_model() if x>0}
        seq = sorted(range(self.n),key=lambda j:sum(
            ((self.t[i,j] in yes) if i<j else (self.t[j,i] not in yes))
            for i in range(self.n) if i!=j))
        B = rows(self.n,edges)
        assert not any((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1
                       for a,b,c,d,e,f in C(seq,6))
        return True,seq

# Truth-table audit, with the six vertex positions FIXED. In particular
# this checks the direction of the asymmetric AP, not just orderability.
P6 = list(C(range(6),2))
aud = Order(6,P6)
for x in aud.t.values():
    aud.s.add_clause([x])
positive = 0
for h in range(1<<15):
    ass = [aud.sel[e] if h>>i&1 else -aud.sel[e] for i,e in enumerate(P6)]
    path = all(h>>P6.index(e)&1 for e in ((0,5),(1,5),(1,4),(2,4),(2,3)))
    assert aud.s.solve(assumptions=ass) != path
    positive += path
aud.s.delete()
assert positive==1024
print("fixed-order DP encoding: 32768 audited, AP-positive",positive,flush=True)

def direct_cnf(edges):
    # Independent proof encoding: no partial paths, selectors or auxiliary
    # variables. For every directed simple blue path explicitly forbid the
    # one ordering of its six vertices that makes it the paper's AP6.
    verts = sorted({v for e in edges for v in e})
    ix = {v:i for i,v in enumerate(verts)}
    n = len(verts)
    B = rows(n,[(ix[a],ix[b]) for a,b in edges])
    t,lt,F = tournament(n)
    clauses = set()
    def visit(path,used):
        if len(path)==6:
            a,f,b,e,c,d = path
            seq = (a,b,c,d,e,f)
            clauses.add(tuple(sorted(-lt(i,j) for i,j in zip(seq,seq[1:]))))
            return
        for v in bits(B[path[-1]] & ~used):
            visit(path+(v,),used|(1<<v))
    for i in range(n):
        visit((i,),1<<i)
    F.extend(sorted(clauses))
    return verts,F,len(clauses)

def certify(edges,sec):
    verts,F,num = direct_cnf(edges)
    with Solver(name="g3",bootstrap_with=F,with_proof=True) as g:
        ans = bounded(g,[],sec)
        if ans is not False:
            return ans, len(verts),num,None
        proof = g.get_proof() or []
    steps = 0
    with Solver(name="m22",bootstrap_with=F) as c:
        for line in proof+["0"]:
            if line.startswith("d"):
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            cl = row[:-1]
            ok,_ = c.propagate(assumptions=[-x for x in cl])
            assert not ok, ("non-RUP direct-order clause",steps,cl)
            c.add_clause(cl)
            steps += 1
            if not cl:
                break
    return False,len(verts),num,steps

def edge_mask(edges):
    return sum(1<<i for i,p in enumerate(pairs25) if p in edges)

cache = []
outcomes = []
for k,h in enumerate(masks):
    E = {p for i,p in enumerate(pairs25) if h>>i&1}
    B = rows(25,E)
    red,ap = counts(B,range(25))
    assert len(E)==89 and red==0
    G = nx.Graph()
    G.add_nodes_from(range(25)); G.add_edges_from(E)
    print("candidate",k,"identity-order redK5/blueAP6",red,ap,flush=True)

    reused = False
    for original,original_core in cache:
        if original_core<=E:
            print("  contains previously RUP-certified blue mask",hex(edge_mask(original_core)),flush=True)
            reused=True
            break
        gm = nx.isomorphism.GraphMatcher(original,G)
        if gm.is_isomorphic():
            mapped={tuple(sorted((gm.mapping[i],gm.mapping[j]))) for i,j in original_core}
            assert mapped<=E
            print("  isomorphic image of certified mask:",hex(edge_mask(mapped)),flush=True)
            reused=True
            break
    if reused:
        outcomes.append("certified unorderable")
        continue
    if monotonic()>deadline-5:
        outcomes.append("unprocessed")
        continue

    o = Order(25,E)
    ans,res = o.query(E,8)
    if ans is True:
        r,a = counts(B,res)
        assert (r,a)==(0,0)
        redmask = sum(1<<i for i,(x,y) in enumerate(pairs25) if not (B[res[x]]>>res[y]&1))
        print("WITNESS order",res,"red lex mask",hex(redmask),"red K5 / ordered blue AP6",r,a,flush=True)
        o.s.delete()
        outcomes.append("25-witness")
        break
    core = res if ans is False else None
    if core is None:
        # Seek a smaller contradiction rather than interpreting a timeout.
        subsets = set()
        for v in range(25):
            for d in (B[v],((1<<25)-1)^B[v]^(1<<v)):
                if 8<=d.bit_count()<=20:
                    subsets.add(d|1<<v)
        cliques = sorted(nx.find_cliques(G),key=lambda c:(-len(c),sorted(c)))[:28]
        for c1,c2 in C(cliques,2):
            s = sum(1<<v for v in set(c1)|set(c2))
            if s.bit_count()>=8:
                subsets.add(s)
        subsets = sorted(subsets,key=lambda s:(
            -sum((B[v]&s).bit_count() for v in bits(s))/(s.bit_count()-1),s))
        for s in subsets[:32]:
            trial = {e for e in E if all(s>>v&1 for v in e)}
            a,x = o.query(trial,.35,5000)
            if a is False:
                core=x
                break
        if core is None:
            a,x = o.query(E,12)
            if a is False:
                core=x
            elif a is True:
                assert counts(B,x)==(0,0)
                redmask=sum(1<<i for i,(p,q) in enumerate(pairs25) if not(B[x[p]]>>x[q]&1))
                print("WITNESS order",x,"red lex mask",hex(redmask),"counts 0 0",flush=True)
                o.s.delete()
                outcomes.append("25-witness")
                break
    if core is None:
        o.s.delete()
        # The independent ordering formulation can have very different
        # proof complexity; try it even when the path-state solver timed out.
        a,n,paths,steps = certify(E,9)
        print("  direct full-graph replay:",a,"n",n,"path clauses",paths,"RUP",steps,flush=True)
        if a is False:
            cache.append((G,E))
            outcomes.append("certified unorderable")
        else:
            outcomes.append("order unknown" if a is None else "direct order SAT; not extracted")
        continue

    initial=len(core)
    for v in sorted(range(25), key=lambda v:sum(v in e for e in core)):
        z = {p for p in core if v not in p}
        if z!=core:
            a,x = o.query(z,.55,9000)
            if a is False:
                core=x
    unknown = 0
    for p in sorted(core):
        if p not in core:
            continue
        a,x = o.query(core-{p},.45,7000)
        if a is False:
            core=x
        elif a is None:
            unknown+=1
    o.s.delete()
    a,n,paths,steps=certify(core,15)
    assert a is not True
    verts=sorted({v for e in core for v in e})
    local=sum(1<<i for i,p in enumerate(C(verts,2)) if p in core)
    print("  initial/final obstruction edges",initial,len(core),"vertices",verts,
          "local BLUE lex mask",hex(local),"25-label BLUE mask",hex(edge_mask(core)),
          "edge-deletion cutoffs",unknown,"direct path clauses",paths,"replayed RUP additions",steps,flush=True)
    if a is False:
        cache.append((G,core))
        outcomes.append("certified unorderable")
    else:
        outcomes.append("DP UNSAT; independent replay timed out")
print("four emitted minimal-blocker candidates:",outcomes,
      "elapsed",round(monotonic()-start,2),flush=True)
```
