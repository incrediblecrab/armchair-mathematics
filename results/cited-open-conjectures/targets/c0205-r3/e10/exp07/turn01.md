```python
from itertools import combinations
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

rows = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
n = len(rows)
V = (1 << n) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def reach(r, x, S):
    seen = 1 << x
    todo = seen
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = r[b.bit_length()-1] & ~(S | seen)
        seen |= fresh
        todo |= fresh
    return seen

arcs = [(x,y) for x in range(n) for y in bits(rows[x])]
cuts = {e: [] for e in arcs}
union = [0]*(V+1)
multiple = [0]*(V+1)
for U in range(1,V+1):
    b = U & -U
    r = rows[b.bit_length()-1]
    u = U ^ b
    union[U] = union[u] | r
    multiple[U] = multiple[u] | (union[u] & r)
    boundary = union[U] & ~U
    if not 1 <= boundary.bit_count() <= 4:
        continue
    for y in bits(boundary & ~multiple[U]):
        x, = (i for i in bits(U) if rows[i] & (1 << y))
        required = boundary ^ (1 << y)
        free = list(bits(V & ~(U | boundary)))
        for d in range(4-required.bit_count()):
            for extra in combinations(free,d):
                Q = required | mask(extra)
                W = V ^ (U | Q)
                cuts[x,y].append((U,Q,W))

# Independently verify all old separator domains by directed reachability.
qs = [mask(c) for d in range(4) for c in combinations(range(n),d)]
for x,y in arcs:
    reduced = rows.copy()
    reduced[x] ^= 1 << y
    blockers = {Q for Q in qs if not Q & ((1<<x)|(1<<y))
                and not (reach(reduced,x,Q) >> y) & 1}
    assert blockers == {Q for U,Q,W in cuts[x,y]}
    assert all(Q.bit_count() >= 2 for Q in blockers)
print("old arcs, old cuts, cuts by |Q|:", len(arcs),
      sum(map(len,cuts.values())), dict(Counter(Q.bit_count()
      for domain in cuts.values() for U,Q,W in domain)))
print("7->0 old cuts (U,Q,W):",
      [(list(bits(U)),list(bits(Q)),list(bits(W))) for U,Q,W in cuts[7,0]],
      flush=True)

pool = IDPool()
cnf = []
def card(vs,k,kind):
    cnf.extend(getattr(CardEnc,kind)(lits=vs,bound=k,vpool=pool,
                                     encoding=EncType.seqcounter).clauses)

# a[i][z]: old i -> new z; b[i][z]: new z -> old i.
a = [[pool.id(('a',i,z)) for z in range(3)] for i in range(n)]
b = [[pool.id(('b',i,z)) for z in range(3)] for i in range(n)]
for i in range(n):
    di = sum((r >> i) & 1 for r in rows)
    assert sorted((rows[i].bit_count(),di)) == [3,4]
    card(a[i]+b[i],2,'equals')
    cnf.append(a[i] if rows[i].bit_count()==3 else b[i])
for z in range(3):
    into = [a[i][z] for i in range(n)]
    out = [b[i][z] for i in range(n)]
    card(into,4,'atleast')
    card(out,4,'atleast')
    card(into+out,9,'atleast')

# Sort entire contact columns lexicographically, not independently by direction.
cols = [[v[i][z] for i in range(n) for v in (a,b)] for z in range(3)]
for left,right in zip(cols,cols[1:]):
    p = pool.id()
    cnf.append([p])
    for l,r in zip(left,right):
        q = pool.id()
        cnf.extend([[-p,l,-r],[-p,l,r,q],[-p,-l,-r,q]])
        p = q

hit_cache = {}
def hit(side,m,z):
    key = side,m,z
    if key not in hit_cache:
        vs = [(a if side=='a' else b)[i][z] for i in bits(m)]
        h = pool.id()
        cnf.extend([[-v,h] for v in vs])
        cnf.append([-h]+vs)
        hit_cache[key] = h
    return hit_cache[key]

guards = {}
for e,domain in cuts.items():
    g = guards[e] = pool.id()
    choices = []
    for U,Q,W in domain:
        c = pool.id()
        choices.append(c)
        # With independent new vertices, z must be deleted precisely when
        # neither shore can host it: U -> z and z -> W both exist.
        bridges = [(hit('a',U,z),hit('b',W,z)) for z in range(3)]
        for excess in combinations(bridges,4-Q.bit_count()):
            cnf.append([-c]+[-lit for pair in excess for lit in pair])
    cnf.append([-g]+choices)

with Solver(name='cadical195',bootstrap_with=cnf) as solver:
    assert solver.solve()
    good = solver.solve(assumptions=list(guards.values()))
    print("simultaneously preserving all 49 old arcs:", "SAT" if good else "UNSAT",
          flush=True)
    if not good:
        core = list(solver.get_core())
        for g in core[:]:
            trial = [v for v in core if v!=g]
            if not solver.solve(assumptions=trial):
                core = trial
        print("surviving contact orbits: 0; inclusion-minimal conflicting arcs:",
              [e for e,g in guards.items() if g in core])
    else:
        pos = set(solver.get_model())
        full = rows.copy()+[0,0,0]
        for i in range(n):
            for z in range(3):
                if a[i][z] in pos: full[i] |= 1 << (n+z)
                if b[i][z] in pos: full[n+z] |= 1 << i
        print("first surviving rows:",full)
        allv = (1<<17)-1
        ss = [mask(c) for d in range(4) for c in combinations(range(17),d)]
        rev = [mask(i for i,r in enumerate(full) if (r>>j)&1) for j in range(17)]
        failed = []
        for s in ss:
            start = next(bits(allv ^ s))
            if any(reach(r,start,s) != allv ^ s for r in (full,rev)):
                failed.append(list(bits(s)))
        removable = []
        for x,r in enumerate(full):
            for y in bits(r):
                reduced = full.copy()
                reduced[x] ^= 1<<y
                if not any(not s & ((1<<x)|(1<<y)) and
                           not (reach(reduced,x,s)>>y)&1 for s in ss):
                    removable.append((x,y))
        print("failed of",len(ss),"connectivity checks:",failed)
        print("arcs without a sole-crossing cut:",removable)
```
