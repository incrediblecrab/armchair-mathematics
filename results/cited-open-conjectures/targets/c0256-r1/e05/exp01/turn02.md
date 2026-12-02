```python
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N, W = 256, 161
V = list(range(1, 128, 2))
idx = {v: i+1 for i, v in enumerate(V)}
nonedges = {3, 25, 37, 43, 87}
start = monotonic()

def un(t):
    t %= N
    return min(t, N-t)

def ratio(a, b):
    q = b*pow(a, -1, N) % N
    return min(un(q), un(pow(q, -1, N)))

def orbit(C):
    return {tuple(sorted(un(u*t) for t in C)) for u in V}

# Master: every normalized jointly active 17-set must satisfy these clauses.
master = Solver(name="glucose4", bootstrap_with=CardEnc.atleast(
    list(idx.values()), bound=17, encoding=EncType.totalizer).clauses)
master.add_clause([idx[1]])
for a, b in combinations(V, 2):
    if ratio(a, b) in nonedges:
        master.add_clause([-idx[a], -idx[b]])

# Mask oracle. Variable 1+j selects j. Step 1 is always active.
# I can thin to W and rotate after a minimum of the prefix discrepancy
# 256*selected - 161*length. Then every prefix has nonnegative discrepancy.
mask = Solver(name="glucose4")
switch = {t: 256+idx[t] for t in V}
back = {v: t for t, v in switch.items()}
for t in V:
    guard = [] if t == 1 else [-switch[t]]
    for j in range(N):
        mask.add_clause(guard+[-1-j, -1-((j+t)%N), -1-((j+2*t)%N)])
mask.add_clause([-256])
top = 320
def fresh():
    global top
    top += 1
    return top

prev = []
for i in range(85):
    xs = [3*i+1, 3*i+2, 3*i+3]
    u, v = fresh(), fresh()
    for x, y in combinations(xs, 2):
        mask.add_clause([x, y, u])
        mask.add_clause([-u, -x, -y])
    mask.add_clause(xs+[v])
    for x in xs:
        mask.add_clause([-v, -x])
    mask.add_clause([-v, u])

    # The cumulative deficit from 2 per triple is at most floor(29*(i+1)/256).
    cur = [fresh() for _ in range(29*(i+1)//256)]
    def imply(k, *ps):
        mask.add_clause([-p for p in ps]+([cur[k-1]] if k <= len(cur) else []))
    imply(1, u)
    imply(2, v)
    for k, p in enumerate(prev, 1):
        imply(k, p)
        imply(k+1, p, u)
        imply(k+2, p, v)
    for k, p in enumerate([None]+prev):
        for length in (1, 2):
            need = (W*(3*i+length)+255)//256-2*i+k
            head = [] if p is None else [-p]
            if need > length:
                mask.add_clause(head)
            elif need > 0:
                for ss in combinations(xs[:length], length-need+1):
                    mask.add_clause(head+list(ss))
    prev = cur
mask.set_phases([-switch[t] for t in V if t != 1])

def query(C, budget):
    assert 1 in C
    mask.conf_budget(budget)
    res = mask.solve_limited(assumptions=[switch[t] for t in sorted(C) if t != 1])
    if res is False:
        return res, {1} | {back[v] for v in mask.get_core()}
    if res is True:
        J = sorted(v-1 for v in mask.get_model() if 1 <= v <= 256)
        assert len(J) >= W
        J = set(J[:W])
        assert all(not any((j+t)%N in J and (j+2*t)%N in J for j in J)
                   for t in C)
        return res, J
    return res, None

C = {1, 11, 15, 21, 29, 31, 47, 51, 55, 57, 59, 69, 71, 73, 77, 81, 97}
cuts = []
while monotonic()-start < 230:
    ok, ans = query(C, 50000)
    if ok is True:
        print("COMMON MASK", sorted(C), "weight", len(ans),
              "J_hex", hex(sum(1 << j for j in ans)), flush=True)
        break
    if ok is None:
        print("MASK QUERY UNRESOLVED", sorted(C), flush=True)
        break

    # A shorter UNSAT core rules out every 17-set containing any of its dilates.
    core = ans
    for t in sorted(core-{1}, reverse=True):
        if t in core:
            smaller, result = query(core-{t}, 1500)
            if smaller is False:
                core = result
    translates = orbit(core)
    rep = min(translates)
    assert rep not in cuts
    cuts.append(rep)
    for cut in translates:
        master.add_clause([-idx[t] for t in cut])
    if len(cuts) <= 3 or len(cuts)%20 == 0:
        print("cut", len(cuts), rep, "orbit", len(translates),
              "seconds", round(monotonic()-start, 2), flush=True)

    master.conf_budget(300000)
    more = master.solve_limited()
    if more is False:
        print("EXHAUSTED: no jointly active 17 odd unsigned steps at weight 161",
              flush=True)
        break
    if more is None:
        print("MASTER BUDGET REACHED", flush=True)
        break
    model = set(master.get_model())
    C = set([t for t in V if idx[t] in model][:17])
    assert len(C) == 17 and 1 in C
else:
    print("TIME BUDGET REACHED", flush=True)

print("UNSAT orbit representatives", cuts, flush=True)
```
