```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

w = "000000011111111111011001111111111111110000001111111111111001111111111111111000000011111111111110000011111111111000101111111111001011111111110000111111111000101111111000000111110101111111000111111000001110001111000111001100110100000"

def counts(n, bits):
    r = dict(zip(combinations(range(n), 2), map(int, bits), strict=True))
    return (sum(r[a,b] & r[b,c] & r[c,d] & r[d,e] & r[a,e]
                for a,b,c,d,e in combinations(range(n), 5)),
            sum(not (r[a,f] | r[b,f] | r[b,e] | r[c,e] | r[c,d])
                for a,b,c,d,e,f in combinations(range(n), 6)))

assert counts(22, w) == (0, 0)
n = 23
V = range(n)
edges = list(combinations(V, 2))
pool = IDPool()
new = pool.id
F = []
add = F.append
x = {(i,j): new() for i,j in edges}
def edge(i,j):
    return x[min(i,j), max(i,j)]

# MC5 is unchanged under a cyclic shift of its five vertices.
arc = {(i,j): [(i+t)%n for t in range(1,(j-i)%n)]
       for i in V for j in V if i != j}
P = {ij: new() for ij in arc}
for (i,j), inside in arc.items():
    if not inside:
        add([-P[i,j]])
    for m in inside:
        add([-edge(i,m), -edge(m,j), P[i,j]])
for i in V:
    for j in V:
        if i != j:
            for c in arc[i,j]:
                add([-P[i,c], -P[c,j], -edge(i,j)])

for b,e in edges:
    if b == 0 or e == n-1 or e-b < 3:
        continue
    o, h = new(), new()
    for a in range(b):
        for f in range(e+1,n):
            add([x[a,f], x[b,f], o])
    for c,d in combinations(range(b+1,e), 2):
        add([x[c,e], x[c,d], h])
    add([-o, x[b,e], -h])

# At v partition its red neighbours into three blue cliques:
# OUT: no clockwise red two-step v->u; IN: no two-step u->v;
# BOTH: both two-steps exist. If neither exists choose one direction
# consistently for the edge. For two BOTH neighbours u,w clockwise
# after v, a red uw closes v->(intermediate)->u->w->(intermediate)->v.
# OUT and IN are cliques in blue by the definition of a two-step.
D = {ij: new() for ij in arc}
H = {ij: new() for ij in edges}
def amo(xs):
    if len(xs) > 1:
        F.extend(CardEnc.atmost(xs, bound=1, vpool=pool,
                                encoding=EncType.seqcounter).clauses)
for i,j in edges:
    labels = [D[i,j], D[j,i], H[i,j]]
    add([-x[i,j], *labels])
    for t in labels:
        add([-t, x[i,j]])
    for a,b in combinations(labels,2):
        add([-a,-b])
    add([-D[i,j], -P[i,j]])
    add([-D[j,i], -P[j,i]])
    add([-H[i,j], P[i,j]])
    add([-H[i,j], P[j,i]])

def thresholds5(xs):
    # Return exact indicators for sizes >=1,...,>=5, and forbid size 6.
    prev = []
    for z in xs:
        if len(prev) == 5:
            add([-prev[4], -z])
        cur = []
        for k in range(min(5,len(prev)+1)):
            y = new()
            cur.append(y)
            a = prev[k] if k < len(prev) else None
            b = prev[k-1] if k else None
            if a is not None:
                add([-a,y])
            add(([-b] if b is not None else []) + [-z,y])
            add([-y] + ([a] if a is not None else []) + [z])
            if b is not None:
                add([-y] + ([a] if a is not None else []) + [b])
        prev = cur
    return prev

deficits = []
for v in V:
    us = [u for u in V if u != v]
    groups = [[D[v,u] for u in us], [D[u,v] for u in us],
              [H[min(u,v),max(u,v)] for u in us]]
    for group in groups:
        for i,j in combinations(range(len(us)),2):
            add([-group[i], -group[j], -edge(us[i],us[j])])
        deficits.extend(-t for t in thresholds5(group))

# Blue edge bound: peel topmost remaining edge per column, rightmost per
# row, topmost per column, rightmost per row. A surviving edge gives a
# blue AP6 by tracing its four predecessors backwards. Capacities of
# the rounds are 22,21,20,19, hence at most 82 blue edges. The three
# red groups per vertex have size <=5 (no blue K6), giving at least
# ceil(23*7/2)=81 blue edges. At most one blue slot is unused, and
# the total deficit of the 69 red groups is at most 345-2*(253-82)=3.
F.extend(CardEnc.atmost(deficits, bound=3, vpool=pool,
                        encoding=EncType.seqcounter).clauses)
Y = {}
slots = {}
for i,j in edges:
    ys = []
    for k, eligible in enumerate((True, i>=1, i>=1 and j<n-1,
                                   i>=2 and j<n-1)):
        if not eligible:
            continue
        y = new()
        ys.append(y)
        Y[k,i,j] = y
        slots.setdefault((k,j if k%2==0 else i),[]).append(y)
        add([-y,-x[i,j]])
    add([x[i,j],*ys])
    for a,b in combinations(ys,2):
        add([-a,-b])
assert len(slots) == 82
holes = []
for ys in slots.values():
    hole = new()
    holes.append(hole)
    add([*ys,hole])
    amo([*ys,hole])
amo(holes)
for (k,i,j),y in Y.items():
    earlier = ([(a,j) for a in range(i)] if k%2==0 else
               [(i,f) for f in range(j+1,n)])
    for a,b in earlier:
        add([-y,x[a,b]] + [Y[t,a,b] for t in range(k) if (t,a,b) in Y])

# Seed only polarities: duplicate vertex 4 with a blue twin edge.
r22 = dict(zip(combinations(range(22),2),w,strict=True))
p = [i if i <= 3 else i-1 for i in V]
hint = [p[i]!=p[j] and r22[p[i],p[j]]=="1" for i,j in edges]
print("22: 0/26334, 0/74613; 23: CNF vars, clauses, blue slots:",
      pool.top,len(F),len(slots),flush=True)

with Glucose4(bootstrap_with=F, with_proof=True) as s:
    s.set_phases([x[ij] if red else -x[ij] for ij,red in zip(edges,hint)])
    timer = Timer(185, s.interrupt)
    start = monotonic()
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("unrestricted",result, s.accum_stats(), "seconds",
          round(monotonic()-start,2),flush=True)
    if result is True:
        model = set(s.get_model())
        bits = "".join("1" if x[ij] in model else "0" for ij in edges)
        cnt = counts(n,bits)
        print("BITS",bits,"COUNTS",cnt,"TUPLES",comb(n,5),comb(n,6),flush=True)
        assert cnt == (0,0)
    elif result is False:
        proof = s.get_proof()
        print("proof lines",len(proof),"sha256",
              sha256("\n".join(proof).encode()).hexdigest(),flush=True)
        with Minisat22(bootstrap_with=F) as ck:
            checked = 0
            for line in proof:
                if line.startswith("d "):
                    continue
                row = list(map(int,line.split()))
                assert row[-1]==0
                cl = row[:-1]
                ok,_ = ck.propagate(assumptions=[-lit for lit in cl])
                assert not ok, ("non-RUP",checked,cl)
                checked += 1
                if not ck.add_clause(cl,no_return=False):
                    print("RUP verified through root conflict:",checked,flush=True)
                    break
            else:
                raise AssertionError("no checked contradiction")
```
