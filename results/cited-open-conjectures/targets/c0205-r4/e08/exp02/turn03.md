```python
from itertools import combinations as C, permutations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

F = [(0,2,4), (0,3,5), (1,2,5), (1,3,4)]
E = [(u,v) for u in range(6) for v in range(6)
     if u % 3 != v % 3 and max(u,v) >= 3]
core = [(u,v) for u in range(6) for v in range(6) if u//2 != v//2]
M = [[tuple(E.index((v,u) if rev else (u,v)) for u,v in enumerate(p))
      for p in permutations((3,4,5)) if all(u != v%3 for u,v in enumerate(p))]
     for rev in (0,1)]

# Independent cap encoding: positive binary clauses for both the degree
# filter and the two alternative perfect matchings in each direction.
local = []
for u in (3,4,5):
    local.extend(C([i for i,e in enumerate(E) if u in e],2))
for a,b in M:
    local.extend((i,j) for i in a for j in b)
masks = [(1<<i)|(1<<j) for i,j in local]
count = sum(all(m & c for c in masks) for m in range(1<<18))
print("unpruned cap CNF:",len(local),"binary clauses,",count,"patterns",flush=True)
assert count == 107

def reach(a,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def rup(base,proof):
    # Deletions can be ignored: extra clauses only strengthen propagation.
    additions = 0
    empty = False
    with Solver(name='m22', bootstrap_with=base) as checker:
        for i,line in enumerate(proof):
            if line.startswith('d'):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok,_ = checker.propagate(assumptions=[-v for v in c])
            if ok:
                return ("not RUP",i,c[:12])
            checker.add_clause(c)
            additions += 1
            if not c:
                empty = True
                break
    assert empty
    return ("checked to empty clause",additions)

def host(t, focal, cost_bound, seconds):
    n = 6+3*t
    full = (1<<n)-1
    ds = [sum(1<<u for u in s) for j in range(3) for s in C(range(n),j)]
    zs = [F[i]+tuple(range(6+3*i,9+3*i)) for i in range(t)]
    blocks = [[(z[u],z[v]) for u,v in E] for z in zs]
    arcs = core+sum(blocks,[])
    tested = blocks[0] if focal else arcs
    pool = IDPool()
    var = {e:pool.id(('a',e)) for e in arcs}
    cnf = []
    for block in blocks:
        cnf.extend([var[block[i]],var[block[j]]] for i,j in local)
    high = {}
    for u in range(n):
        for j in (0,1):
            vs = [var[e] for e in arcs if e[j]==u]
            b = high[u,j] = pool.id(('high',u,j))
            if u<6:
                cnf.extend(list(c) for c in C(vs,len(vs)-2))
            cnf.extend([b]+[-a for a in c] for c in C(vs,4))
            cnf.extend([-b]+list(c) for c in C(vs,len(vs)-3))
        if u<6:
            cnf.append([high[u,0],high[u,1]])

    pays = []
    for e in tested:
        u,v = e
        x = [pool.id(('x',e,w)) for w in range(n)]
        s = {w:pool.id(('s',e,w)) for w in range(n) if w not in e}
        cnf.extend(CardEnc.atmost(list(s.values()),2,vpool=pool).clauses)
        cnf.extend([-x[w],-b] for w,b in s.items())
        cnf.append([x[u]])
        gate = [-var[e],-high[u,0],-high[v,1],-x[v]]
        if cost_bound:
            pay = pool.id(('pay',e))
            pays.append(pay)
            gate.append(pay)
        cnf.append(gate)
        for (w,z),a in var.items():
            if (w,z)!=e and w!=v and z!=u:
                cnf.append([-a,-x[w],x[z]]+([s[z]] if z in s else []))
    if pays:
        cnf.extend(CardEnc.atmost(pays,cost_bound,vpool=pool).clauses)

    label = (t,"one cap" if focal else "whole host",cost_bound)
    cutset = set()
    start = monotonic()
    with Solver(name='g3', bootstrap_with=cnf, with_proof=True) as sat:
        while monotonic()-start < seconds:
            sat.conf_budget(3000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                proof = sat.get_proof()
                result = rup(cnf+list(cutset),proof)
                print(label,"UNSAT",result,"vars",pool.top,"clauses",len(cnf),
                      "connectivity cuts",len(cutset),"proof sha256",
                      sha256('\n'.join(proof).encode()).hexdigest(),
                      "seconds",round(monotonic()-start,2),flush=True)
                return False
            pos = {w for w in sat.get_model() if w>0}
            a = [0]*n
            rev = [0]*n
            for (u,v),b in var.items():
                if b in pos:
                    a[u] |= 1<<v
                    rev[v] |= 1<<u
            deg = [(r.bit_count(),s.bit_count()) for r,s in zip(a,rev)]
            assert all(min(p)>=3 and p!=(3,3) for p in deg)
            new = set()
            for d in ds:
                live = full^d
                root = (live & -live).bit_length()-1
                for direction,adj in enumerate((a,rev)):
                    x = reach(adj,root,live)
                    y = live^x
                    if y:
                        if direction:
                            x,y = y,x
                        new.add(tuple(b for (w,z),b in var.items() if x>>w & y>>z & 1))
            if new:
                assert new.isdisjoint(cutset)
                for c in sorted(new):
                    sat.add_clause(c)
                cutset.update(new)
                continue
            bad = []
            for u,v in arcs:
                if a[u]>>v&1 and deg[u][0]>3 and deg[v][1]>3:
                    a[u] ^= 1<<v
                    if all((d>>u&1 or d>>v&1 or reach(a,u,full^d)>>v&1) for d in ds):
                        bad.append((u,v))
                    a[u] ^= 1<<v
            score = sum(e in tested for e in bad)
            assert score <= cost_bound
            print(label,"SAT, measured score",score,"breakdown [core, caps...]",
                  [sum(e in b for e in bad) for b in [core]+blocks],
                  "outmasks",a,"connectivity cuts",len(cutset),flush=True)
            return True
    print(label,"budget reached; cuts",len(cutset),flush=True)
    return None

for t in (3,4):
    host(t,False,0,25)
for t in (3,4):
    for bound in range(10):
        if host(t,True,bound,10) is not False:
            break
```
