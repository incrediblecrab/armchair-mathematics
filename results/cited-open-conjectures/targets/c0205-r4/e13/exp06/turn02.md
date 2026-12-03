```python
import pickle, time
from itertools import combinations
from collections import Counter
from tempfile import NamedTemporaryFile
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

with open("/tmp/plant4-16-vtr3y3an.pickle", "rb") as f:
    cases = pickle.load(f)

V = range(16)
g = tuple(i ^ 1 if i < 14 else i for i in V)
FULL = (1 << 16) - 1
deletions = [sum(1 << v for v in S) for t in range(4) for S in combinations(V,t)]
assert len(deletions) == 697
def mate(e):
    return g[e[0]], g[e[1]]
def rep(e):
    return min(e, mate(e))
def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def build(P, heavy):
    H = set(heavy)
    assert all(mate(e) in H for e in H)
    assert len(H) == 13 and max(P.bit_count(),16-P.bit_count()) == 9
    assert {e for e in H if e[0] < 8 and 8 <= e[1] < 14} == {(0,8),(1,9)}
    ip, cnf, arc = IDPool(), [], {}
    for u in V:
        for v in V:
            if u == v or (u < 8 and 8 <= v < 14 and (u,v) not in H):
                continue
            if not (P >> u & 1) and P >> v & 1 and (u,v) not in H:
                continue
            arc[u,v] = ip.id(("arc",rep((u,v))))
    cnf.extend([[arc[e]] for e in H])
    def bound(lits, b, lower, guard=None):
        lits = list(lits)
        if lower and b <= 0 or not lower and b >= len(lits):
            return
        if lower and b > len(lits) or not lower and b < 0:
            clauses = [[]]
        else:
            func = CardEnc.atleast if lower else CardEnc.atmost
            clauses = func(lits=lits,bound=b,vpool=ip).clauses
        cnf.extend(([-guard]+c if guard is not None else c) for c in clauses)
    for i in V:
        if i > g[i]:
            continue
        for outward in (False,True):
            row = [a for e,a in arc.items() if e[0 if outward else 1] == i]
            low = bool(P >> i & 1) == outward
            bound(row,4 if low else 5,True)
            if low:
                bound(row,4,False)
    cover = ip.id("cover")
    L = {e:a for e,a in arc.items() if P >> e[0] & 1 and not (P >> e[1] & 1)}
    # h=13 and max(p,q)=9 imply <=4 light arcs; 4-connectivity requires
    # their minimum vertex cover to have size >=4. Thus they form a 4-matching.
    bound(L.values(),4,True,cover)
    bound(L.values(),4,False,cover)
    for i in V:
        bound([a for e,a in L.items() if i in e],1,False,cover)
    guards = {}
    for u,v in sorted({rep(e) for e in H} - {(0,8)}):
        w = guards[u,v] = ip.id(("require",u,v))
        X,Y,Z = [[ip.id((c,u,v,i)) for i in V] for c in "XYZ"]
        for i in V:
            cnf.extend([[X[i],Y[i],Z[i]],[-X[i],-Y[i]],[-X[i],-Z[i]],[-Y[i],-Z[i]]])
        cnf.extend([[X[u]],[Y[v]]])
        bound(Z,3,True)
        bound(Z,3,False)
        for (i,j),a in arc.items():
            if (i,j) != (u,v):
                cnf.append([-w,-X[i],-Y[j],-a])
    return cnf,arc,cover,guards

def replay(E,H):
    adj = [0]*16
    for u,v in E:
        adj[u] |= 1 << v
    def reach(u,active,omit=None):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            i = b.bit_length()-1
            r = adj[i]
            if omit is not None and i == omit[0]:
                r &= ~(1 << omit[1])
            add = r & active & ~seen
            todo |= add
            seen |= add
        return seen
    bad, witnesses = [], {}
    for S in deletions:
        active = FULL ^ S
        root = (active & -active).bit_length()-1
        X = reach(root,active)
        if X != active:
            bad.append((X,active^X))
            continue
        for v in vertices(active):
            X = reach(v,active)
            if X != active:
                bad.append((X,active^X))
                break
        else:
            for e in H:
                u,v = e
                if e in witnesses or S & ((1<<u)|(1<<v)):
                    continue
                X = reach(u,active,e)
                if not X >> v & 1:
                    witnesses[e] = (X,S,active^X)
    return bad,witnesses

def run(P,H):
    cnf,arc,cover,guards = build(P,H)
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        def solve(ass):
            sol.conf_budget(30000)
            return sol.solve_limited(assumptions=ass)
        degree = solve([])
        if degree is not True:
            return ("degree",degree)
        cover_ok = solve([cover])
        if cover_ok is not True:
            return ("matching",cover_ok)
        individual = {e:solve([cover,w]) for e,w in guards.items()}
        if False in individual.values():
            return ("individual",individual)
        ass = [cover,*guards.values()]
        learned = set()
        for iteration in range(150):
            result = solve(ass)
            if result is not True:
                return ("joint",result,len(learned),individual)
            model = set(sol.get_model())
            E = tuple(sorted(e for e,a in arc.items() if a in model))
            bad,wit = replay(E,H)
            if not bad:
                assert len(wit) == len(H)
                assert all(sum(u==i for u,v in E)>=4 and sum(v==i for u,v in E)>=4
                           and (sum(u==i for u,v in E),sum(v==i for u,v in E))!=(4,4) for i in V)
                return ("candidate",E,wit)
            for X,Y in set(bad):
                clause = tuple(sorted({a for (u,v),a in arc.items() if X>>u&1 and Y>>v&1}))
                if clause not in learned:
                    learned.add(clause)
                    sol.add_clause(list(clause))
        return ("iteration limit",len(learned))

start = time.monotonic()
records = []
for k,(P,H) in enumerate(cases):
    if time.monotonic()-start > 260:
        break
    record = run(P,H)
    records.append(record)
    if record[0] == "candidate":
        print(k,record,flush=True)
        break
    if (k+1)%10 == 0:
        print("processed",k+1,Counter(r[0] for r in records),flush=True)
with NamedTemporaryFile(prefix="plant4-decisions-",suffix=".pickle",delete=False) as out:
    pickle.dump(records,out)
    print("decisions:",out.name)
print("stages:",Counter((r[0],r[1] if r[0] in ("degree","matching","joint") else "") for r in records))
print("individual witness outcomes (#true,#false,#unknown):",
      Counter(tuple(list(r[1].values()).count(b) for b in (True,False,None))
              for r in records if r[0]=="individual"))
print("joint details:",[(k,r[:3]) for k,r in enumerate(records) if r[0]=="joint"])
print("elapsed:",round(time.monotonic()-start,2))
```
