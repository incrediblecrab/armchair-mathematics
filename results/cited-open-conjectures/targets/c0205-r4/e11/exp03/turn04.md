```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Locate the obstruction within the already excluded fixed tier: which named
# arcs cannot all be critical? A disabled obligation does not forbid its arc.
V = tuple(range(15))
L,R,T = V[:6],V[6:12],V[12:]
a,b,z = T
ALL = (1<<15)-1
ids = IDPool(start_from=2)
new = ids.id
cnf = [[1]]
E = {}
private = [{3,4},{2,4,5},{0,3},{2},{1,5},{0,1,4}]
for u in V:
    for v in V:
        if u==v or (u in L and v in R) or (u in R and v in L):
            lit = -1
        elif u in L and v in L:
            lit = 1 if v in private[u] else -1
        elif u in R and v in R:
            lit = 1 if u-6 in private[v-6] else -1
        elif (u==b and v in (1,4,5)) or (v==a and u in (7,10,11)):
            lit = -1
        else:
            lit = new()
        E[u,v] = lit

def add(c):
    if 1 not in c: cnf.append([l for l in c if l!=-1])

def am(ls,k,guard=()):
    if 1 in guard: return
    k -= ls.count(1)
    ls = [l for l in ls if abs(l)!=1]
    if k<0:
        add(list(guard))
    elif k<len(ls):
        for c in CardEnc.atmost(ls,k,vpool=ids).clauses:
            add(list(guard)+c)

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

ho,hi = [],[]
for u in V:
    for hs,xs in ((ho,[E[u,v] for v in V]),(hi,[E[v,u] for v in V])):
        h = new()
        hs.append(h)
        ns = [-l for l in xs]
        am(ns,len(xs)-3)
        am(xs,3,[h])
        am(ns,len(xs)-4,[-h])
    add([ho[u],hi[u]])

forced = [sum(1<<v for v in V if E[u,v]==1) for u in V]
nb = [0]*(ALL+1)
cuts = set()
for x in range(1,ALL):
    t = x & -x
    nb[x] = nb[x^t] | forced[t.bit_length()-1]
    rest = ALL^x
    req = nb[x] & rest
    if req.bit_count()>2 or rest.bit_count()<3: continue
    for extra in combinations(bits(rest^req),2-req.bit_count()):
        y = rest^req^sum(1<<i for i in extra)
        cuts.add(tuple(sorted({E[i,j] for i in bits(x) for j in bits(y) if E[i,j]!=-1})))
cnf.extend(map(list,sorted(cuts)))
sel = {}
for (u,v),e in E.items():
    if e==-1: continue
    sel[u,v] = ch = new()
    guard = [-ch,-e,-ho[u],-hi[v]]
    X,Y,S = ([new() for i in V] for side in range(3))
    add(guard+[X[u]]); add(guard+[Y[v]])
    for i in V:
        add(guard+[X[i],Y[i],S[i]])
        add([-X[i],-Y[i]]); add([-X[i],-S[i]]); add([-Y[i],-S[i]])
    am(S,2)
    for (i,j),f in E.items():
        if f!=-1 and (i,j)!=(u,v): add([-X[i],-Y[j],-f])

edge = {s:e for e,s in sel.items()}
start = monotonic()
def solve(sol,ass,sec):
    timer = Timer(max(0.05,sec),sol.interrupt)
    timer.start()
    try: return sol.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); sol.clear_interrupt()

def mirror(e):
    def g(i):
        if i<6: return i+6
        if i<12: return i-6
        return {a:b,b:a,z:z}[i]
    return (g(e[1]),g(e[0]))

def certify(core,tag):
    cs = cnf+[[sel[e]] for e in sorted(core)]
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as s:
        if solve(s,[],18) is not False:
            print(tag,"standalone proof unavailable",flush=True); return
        pf = s.get_proof() or []
    digest = sha256()
    n = 0
    with Solver(name="m22",bootstrap_with=cs) as p:
        empty = False
        for line in pf:
            if line.startswith("d "): continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            ok,_ = p.propagate(assumptions=[-l for l in c])
            assert not ok, (tag,"non-RUP clause",c)
            p.add_clause(c)
            digest.update((" ".join(map(str,c+[0]))+"\n").encode())
            n += 1
            if not c: empty = True; break
        if not empty:
            assert not p.propagate()[0]
            digest.update(b"0\n"); n += 1
    print(tag,"verified RUP additions",n,"sha256",digest.hexdigest(),flush=True)

with Solver(name="g4",bootstrap_with=cnf) as sol:
    pool = set(sel)
    best = None
    tests = [
        ("left terminal incidences",[(u,v) for u,v in pool if (u in L and v in T) or (v in L and u in T)]),
        ("left private and terminal incidences",[(u,v) for u,v in pool if u in L or v in L]),
        ("arcs with terminal head",[(u,v) for u,v in pool if v in T]),
        ("arcs incident to terminals",[(u,v) for u,v in pool if u in T or v in T]),
        ("all",pool)]
    for tag,group in tests:
        ok = solve(sol,[sel[e] for e in sorted(group)],12)
        core = {edge[s] for s in sol.get_core()} if ok is False else None
        print(tag,"obligations",len(group),"SAT?",ok,"core size",None if core is None else len(core),flush=True)
        if core is not None and (best is None or len(core)<len(best)): best = core
    cores = []
    while best is not None and monotonic()-start<155:
        core = set(best)
        decided = True
        for e in sorted(best):
            if e not in core: continue
            if monotonic()-start>=155:
                decided = False; break
            ok = solve(sol,[sel[f] for f in sorted(core-{e})],5)
            if ok is False: core = {edge[s] for s in sol.get_core()}
            if ok is None: decided = False
        print("incompatible obligations",sorted(core),"inclusion-minimal",decided,flush=True)
        cores.append(core)
        pool -= core
        dual = {mirror(e) for e in core}
        if dual<=pool:
            cores.append(dual)
            pool -= dual
            print("disjoint reversed bag-swap image",sorted(dual),flush=True)
        if monotonic()-start>=155: break
        ok = solve(sol,[sel[e] for e in sorted(pool)],12)
        best = {edge[s] for s in sol.get_core()} if ok is False else None
        print("remaining obligations",len(pool),"SAT?",ok,flush=True)
print("disjoint obstructions",len(cores),flush=True)
checked = set()
for i,c in enumerate(cores):
    if monotonic()-start>252: break
    if frozenset(c) not in checked:
        certify(c,"core "+str(i+1))
        checked.add(frozenset({mirror(e) for e in c}))
```
