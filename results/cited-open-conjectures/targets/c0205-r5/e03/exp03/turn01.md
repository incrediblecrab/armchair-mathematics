```python
from itertools import combinations, product
from collections import Counter, defaultdict
from time import monotonic
from sympy import zeros
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

X, Y, V = range(7), range(7, 14), range(14)
F = {(0,7), (1,7), (1,8), (2,9), (3,9), (3,10)}
R = sorted((y,x) for x,y in F)
ALL = (1 << 14) - 1
start = monotonic()

# Group trees by their seven heavy degrees on one side. A tail witness
# supported by w->y forces N+(y) intersect Y = N+_F(w) minus {y},
# hence deg_H(y) = 6 - deg_F(w). The head calculation is its dual.
def profile_hist(side, other, forward):
    f = {w: sum((w,y) in forward for y in side) for w in other}
    choices = {y: Counter(6-f[w] for w in other if (w,y) in forward)
               for y in side}
    hist = Counter()
    for d in product(range(1,6), repeat=7):
        if sum(d) == 13:
            hist[sum(choices[y][i] for y,i in zip(side,d))] += 1
    return dict(sorted(hist.items()))

th = profile_hist(Y, X, F)
hh = profile_hist(X, Y, set(R))
upper = max(th) + max(hh)
print("One-side degree profiles by local-slot upper bound:", th, hh)
print("Upper bound on distinct simultaneous local heavy arcs:", upper, flush=True)

# Exact tree-stage counts before imposing the internal degree constraints.
def trees(forced):
    parent = list(V)
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for y,x in forced:
        parent[root(y)] = root(x)
    ids = {v:i for i,v in enumerate(sorted(set(root(j) for j in V)))}
    L = zeros(len(ids))
    for y,x in product(Y,X):
        if (y,x) in R:
            continue  # contracted if forced; otherwise forbidden
        i,j = ids[root(y)], ids[root(x)]
        if i != j:
            L[i,i] += 1
            L[j,j] += 1
            L[i,j] -= 1
            L[j,i] -= 1
    return int(L[:-1,:-1].det())

print("Labeled tree counts by omitted reverse (None means all present):",
      {str(e): trees([a for a in R if a != e]) for e in [None]+R}, flush=True)

# Find the actual maximum in strongly 4-connected completions, not just
# the profile bound. H is variable; tree and strong-connectivity cuts are
# separated exactly. No symmetry breaking or sampling.
pool = IDPool()
a = {(u,v):pool.id(('a',u,v)) for u in V for v in V if u != v}
sat = Solver(name='g4')
add = sat.add_clause

def card(kind, lits, bound, gate=None):
    clauses = getattr(CardEnc,kind)(lits=list(lits), bound=bound, vpool=pool).clauses
    for c in clauses:
        add(c if gate is None else [-gate]+c)

for x,y in product(X,Y):
    add([a[x,y] if (x,y) in F else -a[x,y]])
for u in V:
    card('equals', (a[u,v] for v in V if v!=u), 4 if u in X else 5)
    card('equals', (a[v,u] for v in V if v!=u), 5 if u in X else 4)
for y in Y:
    add([a[y,x] for x in X])
for x in X:
    add([a[y,x] for y in Y])
card('atleast', (a[e] for e in R), 5)

by_arc = defaultdict(list)
by_side = [[],[]]
by_center = defaultdict(list)

def witness(dual, y, x, w):
    s = pool.id(('w',dual,y,x,w))
    by_arc[y,x].append(s)
    by_side[dual].append(s)
    by_center[dual,x if dual else y].append(s)
    u,v = (x,y) if dual else (y,x)
    def arc(i,j):
        return a[j,i] if dual else a[i,j]
    for lit in (arc(u,w), arc(w,u), arc(u,v), -arc(w,v)):
        add([-s,lit])
    for z in V:
        if z not in (u,v,w):
            b,c = arc(u,z),arc(w,z)
            add([-s,-b,c])
            add([-s,b,-c])

for y,x in product(Y,X):
    for w in X:
        if w != x and (w,y) in F:
            witness(0,y,x,w)
    for w in Y:
        if w != y and (x,w) in F:
            witness(1,y,x,w)

for side,hist in zip(by_side,(th,hh)):
    card('atmost',side,max(hist))
for group in by_center.values():
    # On a P4 the two possible supporters of an internal vertex have
    # different F-degrees; one fixed supporter determines a unique target.
    card('atmost',group,1)

local_tags = []
for e,ws in by_arc.items():
    tag = pool.id(('local',e))
    local_tags.append(tag)
    add([-tag]+ws)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def reach(rows,active):
    wave = seen = active & -active
    while wave:
        adj = 0
        for u in bits(wave):
            adj |= rows[u]
        wave = adj & active & ~seen
        seen |= wave
    return seen

active_sets = [ALL ^ sum(1<<u for u in S)
               for k in range(4) for S in combinations(V,k)]
assert len(active_sets) == 470

def private_cuts(rows,incoming):
    cuts, local = {}, {}
    for P in range(1,ALL):
        if P.bit_count() > 10:
            continue
        N = 0
        for u in bits(P):
            N |= rows[u]
        N &= ~P
        if N.bit_count() != 4:
            continue
        for v in bits(N):
            tails = incoming[v] & P
            if tails.bit_count() != 1:
                continue
            e = (tails.bit_length()-1,v)
            S = N ^ (1<<v)
            Q = ALL ^ (P|S)
            assert Q & (1<<v)
            cuts.setdefault(e,(P,S,Q))
            if min(P.bit_count(),Q.bit_count()) == 2:
                local.setdefault(e,(P,S,Q))
    return cuts,local

seen_cuts = set()
def search(target):
    gate = pool.id(('threshold',target))
    if target:
        card('atleast',local_tags,target,gate)
    models = 0
    while monotonic()-start < 250:
        sat.conf_budget(30000)
        res = sat.solve_limited(assumptions=[gate])
        if res is None:
            continue
        if not res:
            print("Exhausted threshold",target,"models separated",models,flush=True)
            return False
        models += 1
        pos = set(i for i in sat.get_model() if i>0)
        E = {e for e,i in a.items() if i in pos}
        H = sorted((y,x) for y,x in E if y in Y and x in X)
        assert len(H)==13 and len(set(R)&set(H))>=5
        rows = [0]*14
        inc = [0]*14
        ht = [0]*14
        for u,v in E:
            rows[u] |= 1<<v
            inc[v] |= 1<<u
        for y,x in H:
            ht[y] |= 1<<x
            ht[x] |= 1<<y
        P = reach(ht,ALL)
        ok_tree = P == ALL
        if not ok_tree:
            add([a[y,x] for y,x in product(Y,X) if ((P>>y)^(P>>x))&1])
        failures = set()
        for active in active_sets:
            P = reach(rows,active)
            if P != active:
                failures.add((P,active^P))
            Q = reach(inc,active)
            if Q != active:
                failures.add((active^Q,Q))
        for P,Q in failures:
            assert (P,Q) not in seen_cuts
            seen_cuts.add((P,Q))
            add([a[u,v] for u in bits(P) for v in bits(Q)])
        if failures or not ok_tree:
            continue
        cuts,local = private_cuts(rows,inc)
        hs = set(H)
        assert len(hs & local.keys()) >= target and E-hs <= cuts.keys()
        def unpack(c):
            return tuple(tuple(bits(m)) for m in c)
        print("STRONG completion; threshold",target,"models tried",models)
        print("Outgoing masks in vertex order 0..13:",rows)
        print("Heavy tree:",H,"deletion sets passed:",len(active_sets))
        print("Distinct local heavy arcs:",len(hs & local.keys()),
              "critical heavy arcs:",len(hs & cuts.keys()),"critical arcs:",len(cuts),"/",len(E))
        print("Heavy private (P,S,Q) certificates:",
              {e:unpack(local[e] if e in local else cuts[e]) for e in H if e in cuts})
        print("Dispensable heavy arcs:",[e for e in H if e not in cuts],flush=True)
        return True
    print("Time limit at threshold",target,"models",models,"learned cuts",len(seen_cuts),flush=True)
    return None

for target in range(upper,-1,-1):
    if search(target) is not False:
        break
sat.delete()
```
