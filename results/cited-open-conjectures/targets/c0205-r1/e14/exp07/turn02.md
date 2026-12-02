```python
import gzip, json, time, threading
from collections import Counter
from itertools import combinations
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

p = Path("/tmp/switch21_75t5krky")
with gzip.open(p/"problem.json.gz", "rt") as f:
    data = json.load(f)
F = data["F"][:data["base_len"]]
del data["F"]
E = list(map(tuple, data["E"]))
A = dict(zip(E, data["A"]))
edge = {a:e for e,a in A.items()}
H = {A[tuple(e)] for e in data["H"]}
I = {A[tuple(e)] for e in data["I"]}
fixed = list(map(tuple, data["fixed"]))
cuts = [tuple(sorted(c)) for c in F[-5265:]]
cutset = set(cuts)
assert len(cutset) == 5265 and all(a in edge for C in cuts for a in C)
rot = {a:A[(u+7)%21,(v+7)%21] for (u,v),a in A.items()}
def rotate(C):
    return tuple(sorted(rot[a] for a in C))
assert {rotate(C) for C in cuts} == cutset
reps = sorted((C for C in cuts if C == min(C,rotate(C),rotate(rotate(C)))),
              key=lambda C:(len(C),C))

# Bit j records a hit on minimal cut j. A present heavy arc is critical
# exactly when it hits a cut not hit by two distinct present arcs.
inc = {a:0 for a in edge}
for j,C in enumerate(cuts):
    for a in C: inc[a] |= 1<<j
best = {}
models = Counter()
def score(P):
    used = H & P
    par = list(range(21))
    def root(i):
        while i != par[i]:
            i = par[i]
        return i
    for a in used:
        u,v = map(root,edge[a])
        if u == v: return
        par[u] = v
    r = 9-len(P & I)
    hit = multi = 0
    for a in P:
        multi |= hit & inc[a]
        hit |= inc[a]
    assert hit.bit_count() == len(cuts)
    critical = [a for a in used if inc[a] & ~multi]
    models[r] += 1
    if r not in best or len(critical) > best[r][0]:
        rows = [0]*21
        for u,v in fixed + [edge[a] for a in P]: rows[u] |= 1<<v
        best[r] = [len(critical),len(used),rows,sorted(edge[a] for a in critical)]

# Determine exact feasible private (cut,heavy arc) pairs over all port
# choices and legal trades, with strong connectivity, even allowing cycles.
# For each cut force all nonheavy hits off and at most one heavy hit.
# The cut clause forces at least one. Enumerate only the possible sole hits.
top = max(abs(a) for c in F for a in c)
eligible = {}
start = time.monotonic()
calls = finished = 0
timeout = False
with Solver(name="g4", bootstrap_with=F) as s:
    timer = threading.Timer(230, s.interrupt)
    timer.start()
    try:
        for C in reps:
            if time.monotonic()-start >= 230: break
            U = sorted(H.intersection(C))
            g = top+1
            top = g
            if len(U) > 5:
                enc = CardEnc.atmost(U,1,top_id=top,encoding=EncType.seqcounter)
                top = max(top,enc.nv)
                s.append_formula([[-g,*c] for c in enc.clauses])
            else:
                for a,b in combinations(U,2): s.add_clause([-g,-a,-b])
            ass = [g,*(-a for a in C if a not in H)]
            Q = []
            while len(Q) < len(U):
                if time.monotonic()-start >= 230:
                    timeout = True
                    break
                ok = s.solve_limited(assumptions=ass,expect_interrupt=True)
                calls += 1
                if ok is None:
                    timeout = True
                    break
                if not ok: break
                P = {a for a in s.get_model() if a in edge}
                sole, = P.intersection(C)
                assert sole in U and sole not in Q
                Q.append(sole)
                ass.append(-sole)
                score(P)
            if timeout: break
            s.add_clause([-g])
            for _ in range(3):
                if C in eligible: assert eligible[C] == sorted(Q)
                eligible[C] = sorted(Q)
                C = rotate(C)
                Q = [rot[a] for a in Q]
            finished += 1
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

print("completed cut orbits",finished,"/",len(reps),"SAT calls",calls,
      "seconds",round(time.monotonic()-start,2))
print("feasible heavy choices per processed labelled cut",
      sorted(Counter(map(len,eligible.values())).items()))
print("feasible private pairs",sum(map(len,eligible.values())))
print("forest models encountered (not distinct)",sorted(models.items()))
print("best observed by trades: [critical, heavy, rows, critical arcs]",best)
with gzip.open(p/"private-feasible.json.gz","wt") as f:
    json.dump(dict(complete=(finished==len(reps)),
                   pairs=[[C,Q] for C,Q in eligible.items() if Q],best=best),f)
```
