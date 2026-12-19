```python
from itertools import combinations, permutations
from collections import Counter
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Close the gap between the lower bound of 10 removable arcs and the
# observed 12. Optimize simultaneous criticality, without any forest bound.
V = range(12)
b = [1 << v for v in V]
ALL = 4095
def mask(vs):
    return sum(b[v] for v in vs)

E = [(u,v) for u in V for v in V if u != v and
     (max(u,v) >= 9 or (u//3 <= v//3 and u%3 <= v%3))]
I = {e:i for i,e in enumerate(E,1)}
SS = [mask(T) for k in range(3) for T in combinations(V,k)]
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
                    if bool(A&b[v]) != bool(d):
                        m |= b[w]
                images.append(m)
    return min(images)

orbits = Counter(canonical(b[8]|mask(T))
                 for T in combinations([v for v in V if v not in (0,8)],5))
assert len(orbits)==31 and sum(orbits.values())==252

def adj(edges):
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
    rows,cols = adj(edges)
    bad = set()
    for s in SS:
        r = ALL ^ s
        start = r & -r
        x,y = reach(rows,start,r),reach(cols,start,r)
        if x!=r:
            bad.add((x,r^x))
        if y!=r:
            bad.add((r^y,y))
    return bad

def audit(A,edges):
    rows,cols = adj(edges)
    assert not cuts(edges)
    for v in V:
        o,i = rows[v].bit_count(),cols[v].bit_count()
        assert (o==3 and i>=4) if A&b[v] else (i==3 and o>=4)
    critical,removable = {},[]
    for u,v in sorted(edges):
        bad = cuts(edges-{(u,v)})
        if not bad:
            assert not A&b[u] and A&b[v]
            removable.append((u,v))
        elif not A&b[u] and A&b[v]:
            x,y = min(bad)
            s = ALL ^ (x|y)
            assert x&b[u] and y&b[v] and s.bit_count()<=2
            assert [(i,j) for i,j in edges if x&b[i] and y&b[j]]==[(u,v)]
            critical[u,v] = (s,x)
    return removable,critical

def run(A):
    P = IDPool(start_from=88)
    H = [e for e in E if not A&b[e[0]] and A&b[e[1]]]
    with Solver(name="g4") as sol:
        for v in V:
            for side,low in ((0,bool(A&b[v])),(1,not bool(A&b[v]))):
                ids = [I[e] for e in E if e[side]==v]
                enc = CardEnc.equals if low else CardEnc.atleast
                sol.append_formula(enc(ids,bound=3 if low else 4,vpool=P).clauses)

        def model(ass=()):
            while sol.solve(assumptions=list(ass)):
                m = set(sol.get_model())
                edges = {e for e in E if I[e] in m}
                bad = cuts(edges)
                if not bad:
                    return m,edges
                for x,y in sorted(bad):
                    sol.add_clause([I[i,j] for i,j in E if x&b[i] and y&b[j]])
            return None

        if model() is None:
            return None
        paid,claimed = [],[]
        for u,v in H:
            e = (u,v)
            c,r = P.id(),P.id()
            claimed.append(c)
            paid.append(r)
            # Every selected heavy arc is either witnessed or paid for.
            sol.add_clause([-I[e],c,r])
            sol.add_clause([-r,I[e]])
            sol.add_clause([-c,I[e]])
            sol.add_clause([-r,-c])
            X,S = [[P.id() for i in V] for side in range(2)]
            for i in V:
                sol.add_clause([-X[i],-S[i]])
            sol.append_formula(CardEnc.atmost(S,bound=2,vpool=P).clauses)
            sol.add_clause([-c,X[u]])
            sol.add_clause([-c,-X[v]])
            sol.add_clause([-c,-S[v]])
            for i,j in E:
                if (i,j)!=e:
                    sol.add_clause([-X[i],-I[i,j],X[j],S[j]])
            # When c is false the empty X,S assignment always works.

        def minimize(lits,initial):
            m,edges = initial
            hi = sum(z in m for z in lits)
            lo = 0
            while lo<hi:
                mid = (lo+hi)//2
                guard = P.id()
                for cl in CardEnc.atmost(lits,bound=mid,vpool=P).clauses:
                    sol.add_clause([-guard]+cl)
                ans = model([guard])
                if ans is None:
                    lo = mid+1
                else:
                    m,edges = ans
                    hi = sum(z in m for z in lits)
                    assert lo<=hi<=mid
                sol.add_clause([-guard])
            return lo,edges

        initial = model()
        assert initial is not None
        nrem,g = minimize(paid,initial)
        nmiss,g2 = minimize([-c for c in claimed],initial)
        rem,crit = audit(A,g)
        maxcrit = len(H)-nmiss
        assert len(rem)==nrem and len(audit(A,g2)[1])==maxcrit
        return nrem,maxcrit,g,rem,crit

profile = Counter()
best = None
record = None
for A,mult in sorted(orbits.items()):
    res = run(A)
    if res is None:
        profile[None] += mult
        continue
    nrem,maxcrit,g,rem,crit = res
    profile[nrem,maxcrit] += mult
    print("A",A,"multiplicity",mult,"min removable",nrem,
          "max simultaneously critical heavy",maxcrit,flush=True)
    key = (nrem,-len(crit),len(g))
    if best is None or key<best:
        best = key
        record = (A,adj(g)[0],len(g),rem,crit)
assert sum(profile.values())==252
print("labelled profile (min removable, max critical heavy):",dict(profile))
print("sharp minimizer (A, row masks, arc count, removable, critical heavy -> (S,X)):",record)
```
