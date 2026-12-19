```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Direct obstruction independent of the forest theorem: for each role
# assignment, find the heavy arcs that cannot be critical in ANY strong
# completion. Minimize how many of these arcs a strong completion must use.
V = range(12)
b = [1 << i for i in V]
ALL = 4095
def mask(vs):
    return sum(b[v] for v in vs)

E = [(u,v) for u in V for v in V if u != v and
     (max(u,v) >= 9 or (u//3 <= v//3 and u%3 <= v%3))]
I = {e:i for i,e in enumerate(E,1)}
SS = [mask(s) for k in range(3) for s in combinations(V,k)]
assert (len(E),len(SS)) == (87,79)

def canonical(A):
    images = []
    for p in permutations(range(9,12)):
        for t in (0,1):
            for d in (0,1):
                m = 0
                for v in V:
                    w = p[v-9] if v>=9 else (3*(v%3)+v//3 if t else v)
                    if d and w<9:
                        w = 8-w
                    if bool(A & b[v]) != bool(d):
                        m |= b[w]
                images.append(m)
    return min(images)

orbits = Counter(canonical(b[8] | mask(T))
                 for T in combinations([v for v in V if v not in (0,8)],5))
assert len(orbits)==31 and sum(orbits.values())==252

def adjacency(edges):
    out,inc = [0]*12,[0]*12
    for u,v in edges:
        out[u] |= b[v]
        inc[v] |= b[u]
    return out,inc

def reach(rows,root,alive):
    seen = todo = root
    while todo:
        z = todo & -todo
        todo ^= z
        new = rows[z.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def cuts(edges):
    out,inc = adjacency(edges)
    bad = set()
    for s in SS:
        r = ALL ^ s
        root = r & -r
        x,y = reach(out,root,r),reach(inc,root,r)
        if x!=r:
            bad.add((x,r^x))
        if y!=r:
            bad.add((r^y,y))
    return bad

def strong_model(sol,ass):
    while sol.solve(assumptions=ass):
        m = set(sol.get_model())
        edges = {e for e in E if I[e] in m}
        bad = cuts(edges)
        if not bad:
            return edges
        for x,y in sorted(bad):
            sol.add_clause([I[u,v] for u,v in E if x&b[u] and y&b[v]])
    return None

best = 88
best_record = None
def inspect(A,H,edges):
    global best,best_record
    rows,cols = adjacency(edges)
    for v in V:
        i,o = cols[v].bit_count(),rows[v].bit_count()
        assert (o==3 and i>=4) if A&b[v] else (i==3 and o>=4)
    critical,removable = {},[]
    for u,v in sorted(edges & H):
        rows[u] ^= b[v]
        for s in SS:
            if s & (b[u]|b[v]):
                continue
            x = reach(rows,b[u],ALL^s)
            if not x&b[v]:
                critical[u,v] = (s,x)
                break
        else:
            removable.append((u,v))
        rows[u] |= b[v]
    if len(removable)<best:
        best = len(removable)
        best_record = A,rows[:],critical,removable,len(edges)
    return set(removable)

def run(A):
    p = IDPool(start_from=88)
    clauses = []
    for v in V:
        for side,low in ((0,bool(A&b[v])),(1,not bool(A&b[v]))):
            ids = [I[e] for e in E if e[side]==v]
            enc = CardEnc.equals if low else CardEnc.atleast
            clauses.extend(enc(ids,bound=3 if low else 4,vpool=p).clauses)
    H = {(u,v) for u,v in E if not A&b[u] and A&b[v]}
    with Solver(name="g4",bootstrap_with=clauses) as base:
        initial = strong_model(base,[])
        if initial is None:
            return None
        inspect(A,H,initial)
        # One X,S,Y partition; pick[e] designates the only permitted
        # crossing. Reuse this solver but require a different e per query.
        X,S,Y = ([p.id() for v in V] for side in range(3))
        pick = {e:p.id() for e in sorted(H)}
        U = set()
        with Solver(name="g4",bootstrap_with=clauses) as wit:
            for v in V:
                three = [X[v],S[v],Y[v]]
                wit.add_clause(three)
                for j,k in combinations(three,2):
                    wit.add_clause([-j,-k])
            wit.append_formula(CardEnc.atmost(S,bound=2,vpool=p).clauses)
            wit.append_formula(CardEnc.atmost(list(pick.values()),bound=1,vpool=p).clauses)
            for u,v in E:
                e = (u,v)
                clause = [-X[u],-Y[v],-I[e]]
                if e in H:
                    w = pick[e]
                    clause.append(w)
                    for lit in (I[e],X[u],Y[v]):
                        wit.add_clause([-w,lit])
                wit.add_clause(clause)
            for e in sorted(H):
                g = strong_model(wit,[pick[e]])
                if g is None:
                    U.add(e)
                else:
                    assert e in g and e not in inspect(A,H,g)
        if not U:
            return len(H),0,0
        # Every selected edge in U is necessarily removable. Other heavy
        # arcs may also be removable; do not count them in this lower bound.
        lo,hi = 0,len(initial & U)
        with ITotalizer(lits=[I[e] for e in sorted(U)],ubound=hi,top_id=p.top) as tot:
            base.append_formula(tot.cnf.clauses)
            while lo<hi:
                mid = (lo+hi)//2
                g = strong_model(base,[-tot.rhs[mid]])
                if g is None:
                    lo = mid+1
                else:
                    assert g & U <= inspect(A,H,g)
                    hi = len(g & U)
        return len(H),len(U),lo

t0 = monotonic()
profile = Counter()
for A,mult in sorted(orbits.items()):
    res = run(A)
    profile[None if res is None else res[2]] += mult
    print("A",A,"multiplicity",mult,"(potential heavy, never witnessable, min selected never witnessable)",
          res,"elapsed",round(monotonic()-t0,1),flush=True)
print("labelled lower-bound profile",dict(profile))
print("lowest observed removable count",best,
      "(A, row masks, critical heavy -> (S,X), removable, total arcs)",best_record)
```
