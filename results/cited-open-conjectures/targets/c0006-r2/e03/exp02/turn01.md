```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
V = range(1, 24)
E = {e: i for i, e in enumerate(combinations(V, 2), 1)}
nv = len(E)

def var():
    global nv
    nv += 1
    return nv

P = {p: var() for p in range(1, 25)}  # 24 denotes no blue neighbour
F = {i: var() for i in V}
M = {(s, a, t): var() for s in (4, 6) for a in V for t in V
     if t - a >= s - 1}
cnf = [list(P.values())]
for u, v in combinations(P.values(), 2):
    cnf.append([-u, -v])

for a, b, c, d in combinations(V, 4):
    cnf.append([-E[a,b], -E[b,c], -E[c,d], -E[a,d]])
    cnf.append([E[a,d], E[b,d], E[b,c], M[4,a,d]])

# M[s,a,t] is forced by every blue AP_s starting at a and ending at most at t.
for (s, a, t), m in M.items():
    if t < 23:
        cnf.append([-m, M[s,a,t+1]])

for a, b, t in combinations(V, 3):
    if (4, b, t-1) in M:
        cnf.append([E[a,t], E[b,t], -M[4,b,t-1], M[6,a,t]])
    if (6, b, t-1) in M:
        cnf.append([E[a,t], E[b,t], -M[6,b,t-1]])

for p, sel in P.items():
    for i in V:
        m = M.get((6, i, 23))
        if i < p:
            cnf.append([-sel, F[i]])
        elif i == p or m is None:
            cnf.append([-sel, -F[i]])
        else:
            cnf.extend(([-sel, -m, F[i]], [-sel, m, -F[i]]))

for a, b, c in combinations(V, 3):
    cnf.append([-E[a,b], -E[b,c], -F[a], -F[c]])

def certificate(model):
    positive = {x for x in model if x > 0}
    red = {e for e, v in E.items() if v in positive}
    p, = [i for i, v in P.items() if v in positive]

    def blue_ap(xs):
        path = [xs[i//2] if i % 2 == 0 else xs[-1-i//2]
                for i in range(len(xs))]
        return all((min(i,j), max(i,j)) not in red for i,j in zip(path, path[1:]))

    marks = set()
    ap6 = 0
    for xs in combinations(V, 6):
        if blue_ap(xs):
            marks.add(xs[0])
            ap6 += 1
    paths = [(a,b,c) for a,b,c in combinations(V, 3)
             if (a,b) in red and (b,c) in red]
    feasible = []
    for q in P:
        forced = {i for i in V if i < q or (i > q and i in marks)}
        if not any(a in forced and c in forced for a,b,c in paths):
            feasible.append(q)
    assert p in feasible
    forced = {i for i in V if i < p or (i > p and i in marks)}
    red.update((i,24) for i in forced)
    W = range(1, 25)
    mc4 = sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
              for a,b,c,d in combinations(W, 4))
    ap8 = sum(blue_ap(xs) for xs in combinations(W, 8))
    assert (mc4, ap8) == (0, 0)
    print("SAT; selected p:", p, "all feasible p for this prefix:", feasible)
    print("prefix blue AP6:", ap6, "marked starts:", sorted(marks))
    print("prefix red increasing two-edge paths:", len(paths), "F:", sorted(forced))
    print("red edges:", len(red), "red MC4:", mc4, "blue AP8:", ap8)
    print("red row masks in hex, for i=1..23, bit (j-i-1) represents edge (i,j):")
    print(" ".join(format(sum(1 << (j-i-1) for j in range(i+1,25)
                              if (i,j) in red), "x") for i in V), flush=True)

def check_rup(proof):
    # Deletions can be ignored for a RUP-only proof.
    with Solver(name="m22", bootstrap_with=cnf) as check:
        additions = 0
        for line in proof:
            if line.startswith("d"):
                continue
            nums = list(map(int, line.split()))
            assert nums and nums[-1] == 0
            c = nums[:-1]
            consistent, _ = check.propagate(assumptions=[-x for x in c])
            if consistent:
                print("proof not verified by RUP at addition", additions + 1)
                return False
            additions += 1
            if not c:
                print("UNSAT independently RUP-checked; additions:", additions)
                return True
            check.add_clause(c)
        print("proof lacked a checked empty clause")
        return False

print("unrestricted prefix edges:", len(E), "selectors:", len(P),
      "variables:", nv, "clauses:", len(cnf), flush=True)

for name, cutoff, block_seed in (("g4", 85, False), ("cadical195", 220, True),
                                ("g4", 262, True)):
    with Solver(name=name, bootstrap_with=cnf, with_proof=(name == "g4")) as sol:
        phases = []
        for (i,j), v in E.items():
            blue = ((i-1)//7 == (j-1)//7) if block_seed else (j-i <= 6)
            phases.append(-v if blue else v)
        sol.set_phases(phases + [P[1]] + [-P[i] for i in range(2,25)])
        ans = None
        while ans is None and monotonic() - start < cutoff:
            sol.conf_budget(3000)
            ans = sol.solve_limited()
        print(name, "answer:", ans, "conflicts:", sol.accum_stats()["conflicts"],
              "elapsed:", round(monotonic()-start, 1), flush=True)
        if ans is True:
            certificate(sol.get_model())
            break
        if ans is False and name == "g4" and check_rup(sol.get_proof()):
            break
```
