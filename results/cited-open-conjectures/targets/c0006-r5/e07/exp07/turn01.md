```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
V = range(35)
blocks = [tuple(range(5*h, 5*h+5)) for h in range(7)]
nv = 0
cnf = []

def var():
    global nv
    nv += 1
    return nv

on = [var() for _ in V]
pick = [var() for _ in V]
red, blue = {}, {}
for B in blocks:
    cnf.append([on[B[0]]])
    cnf.append([pick[i] for i in B])
    for i in B:
        cnf.append([-pick[i], on[i]])
    for i, j in zip(B, B[1:]):
        cnf.append([-on[j], on[i]])
    for i, j in combinations(B, 2):
        cnf.append([-pick[i], -pick[j]])
        blue[i, j] = on[j]

for i, j in combinations(V, 2):
    gap = j//5 - i//5
    if gap not in (1, 2, 5, 6):
        continue
    r, b = var(), var()
    red[i, j], blue[i, j] = r, b
    cnf.extend([[-on[i], -on[j], r, b], [-r, -b],
                [-r, on[i]], [-r, on[j]], [-b, on[i]], [-b, on[j]]])
    if gap == 1:
        cnf.append([-pick[i], -pick[j], r])

# A red MC6 splits into two red two-step paths and two joining edges.
two = {}
for i, k in combinations(V, 2):
    if k//5 - i//5 not in (2, 3):
        continue
    t = two[i, k] = var()
    for j in range(i+1, k):
        if (i,j) in red and (j,k) in red:
            cnf.append([-red[i,j], -red[j,k], t])
for a,c,d,f in combinations(V, 4):
    if ((a,c) in two and (d,f) in two and (c,d) in red
            and f//5-a//5 >= 5 and (a,f) in red):
        cnf.append([-two[a,c], -red[c,d], -two[d,f], -red[a,f]])

# For the blue path a-f-b-e-c-d, encode its outer and inner elbows.
outer, inner = {}, {}
for i,j in blue:
    left = [blue[a,j] for a in range(i) if (a,j) in blue]
    inside = [blue[i,d] for d in range(i+1,j) if (i,d) in blue]
    if left:
        t = outer[i,j] = var()
        for u in set(left):
            cnf.append(list(dict.fromkeys((-blue[i,j], -u, t))))
    if inside:
        t = inner[i,j] = var()
        for u in set(inside):
            cnf.append(list(dict.fromkeys((-blue[i,j], -u, t))))
for b,c,e,f in combinations(V, 4):
    if (b,f) in outer and (b,e) in blue and (c,e) in inner:
        cnf.append([-outer[b,f], -blue[b,e], -inner[c,e]])

profiles = [p for p in product(range(1,6), repeat=7) if sum(p)==28]
seeds = [(4,)*7, (3,5,4,4,4,5,3)]
profiles.sort(key=lambda p: (0,seeds.index(p)) if p in seeds else
              (1, sum((s-4)**2 for s in p), p))
def assumptions(p):
    return [on[i] if i%5 < p[i//5] else -on[i] for i in V]

def certificate(p, model):
    positive = set(x for x in model if x>0)
    live = [i for i in V if i%5<p[i//5]]
    A = {(i,j) for (i,j),r in red.items()
         if j//5-i//5 in (1,2) and r in positive and i in live and j in live}
    reach = set(A)
    for _ in range(4):
        reach = {(i,j) for i,k in reach for h,j in A if h==k}
    R = {(i,j) for i,j in combinations(live,2)
         if (i,j) in A or j//5-i//5 in (3,4)
         or (j//5-i//5 >= 5 and (i,j) not in reach)}
    mc = ap = total = 0
    for a,b,c,d,e,f in combinations(live,6):
        total += 1
        mc += all(x in R for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap += all(x not in R for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    path = [i for i in live if pick[i] in positive]
    assert len(path)==7 and all(x in A for x in zip(path,path[1:]))
    print("CANDIDATE sizes", p, "path (1-based)", [live.index(i)+1 for i in path])
    print("short-edge red masks by vertex; bit j-1 denotes vertex j:",
          [hex(sum(1<<j for j,v in enumerate(live) if (u,v) in A)) for u in live])
    print("red edges",len(R),"sextuples",total,"red MC6",mc,"blue AP6",ap,flush=True)
    assert total==376740 and mc==ap==0

print("profiles",len(profiles),"variables",nv,"clauses",len(cnf),flush=True)
pending = dict((p, frozenset(assumptions(p))) for p in profiles)
counts = Counter()
with Solver(name="cadical195", bootstrap_with=cnf) as s:
    for budget in (3000, 15000, 75000, 400000):
        for p in list(pending):
            if p not in pending or monotonic()-start > 260:
                continue
            s.conf_budget(budget)
            ans = s.solve_limited(assumptions=assumptions(p))
            counts[str(ans)] += 1
            if ans is True:
                certificate(p,s.get_model())
                pending.clear()
                break
            if ans is False:
                core = frozenset(s.get_core() or [])
                assert core <= pending[p]
                removed = [q for q,units in pending.items() if core <= units]
                for q in removed:
                    del pending[q]
                if core:
                    s.add_clause([-x for x in sorted(core)])
            if p in seeds:
                print("seed",p,"budget",budget,"result",ans,
                      "remaining",len(pending),flush=True)
        print("budget",budget,"calls",dict(counts),"unresolved",len(pending),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not pending or monotonic()-start > 260:
            break
print("unresolved examples",list(pending)[:12])
```
