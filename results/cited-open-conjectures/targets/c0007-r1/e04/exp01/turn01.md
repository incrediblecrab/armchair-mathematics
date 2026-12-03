```python
from itertools import combinations as C
from math import comb
from threading import Timer
from time import monotonic
from shutil import which
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def edges(n):
    return {ij: t for t, ij in enumerate(C(range(1, n + 1), 2), 1)}

def counts(n, red):
    V = range(1, n + 1)
    k5 = sum(all(ij in red for ij in C(X, 2)) for X in C(V, 5))
    ap6 = sum(all(ij not in red for ij in ((a,f),(b,f),(b,e),(c,e),(c,d)))
              for a,b,c,d,e,f in C(V, 6))
    return k5, ap6

def starts(V, red):
    return sorted({a for a,b,c,d in C(V, 4)
                   if all(ij not in red for ij in ((a,d),(b,d),(b,c)))})

def timed_solve(s, seconds):
    t = Timer(seconds, s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def check_rup(F, proof, seconds):
    # Ignore deletions: retaining old clauses only strengthens propagation.
    end = monotonic() + seconds
    steps = 0
    with Solver(name='m22', bootstrap_with=F) as chk:
        for line in list(proof) + ['0']:
            if monotonic() >= end:
                return 'checker timeout', steps
            if line.startswith('d'):
                continue
            row = list(map(int, line.split()))
            assert row and row[-1] == 0
            clause = row[:-1]
            ok, _ = chk.propagate(assumptions=[-x for x in clause])
            if ok:
                return 'not RUP', steps
            steps += 1
            if not clause:
                return 'checked', steps
            chk.add_clause(clause)
    raise AssertionError

def mask_of(n, red):
    return hex(sum(1 << (i-1) for ij,i in edges(n).items() if ij in red))

small = {ij for ij,i in edges(12).items() if (0x55295ebbc1a0570 >> (i-1)) & 1}
red24 = small | {(i+12,j+12) for i,j in small} | {
    (i,j) for i in range(1,13) for j in range(13,25)}
z = counts(24, red24)
assert z == (0,0)
cliques = [Q for Q in C(range(1,25),4) if all(ij in red24 for ij in C(Q,2))]
p = max(Q[0] for Q in cliques)
Qs = [Q for Q in cliques if Q[0] == p]
A = starts(range(1,p), red24)
print("24-vertex control: counts", z, "over", (comb(24,5),comb(24,6)),
      "p", p, "number of maximal-minimum Q", len(Qs), "example", Qs[0], "starts", A)
for Q in Qs:
    for b in A:
        covering = [q for q in Q if (b,q) not in red24]
        assert covering and all((a,q) in red24 for q in covering for a in range(1,b))
print("External proof checker:", which('drat-trim'), flush=True)

# Removing the starts leaves a prefix subsequence with no blue AP4.
# Certify small bounds on such subsequences rather than assuming conjecture 4.22.
core_max = {}
for k,n in [(3,8),(4,11),(5,15)]:
    E = edges(n)
    V = range(1,n+1)
    F = [[-E[ij] for ij in C(X,2)] for X in C(V,k)]
    F += [[E[a,d],E[b,d],E[b,c]] for a,b,c,d in C(V,4)]
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        ans = timed_solve(s, 15)
        if ans is False:
            status, steps = check_rup(F, s.get_proof(), 20)
            print("AP4-free core k,n", k,n, status, steps, flush=True)
            if status == 'checked':
                core_max[k] = n-1
        else:
            print("AP4-free core k,n", k,n, "SAT" if ans else "unknown", flush=True)

# Every placement with m vertices before p contains this same ordered
# subinstance: retain the prefix and Q, deleting only vertices outside them.
# At m=21 this is the full 25-vertex branch. A smaller projected SAT model
# is not a 25-vertex witness. A projected UNSAT excludes *all* Q with that
# prefix length or longer. Keep both original forbidden-copy clause families.
def projection(m):
    n = m+4
    E = edges(n)
    V = range(1,n+1)
    P = range(1,m+1)
    Q = tuple(range(m+1,n+1))
    F = [[-E[ij] for ij in C(X,2)] for X in C(V,5)]
    F += [[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(V,6)]
    F += [[E[ij]] for ij in C(Q,2)]
    F += [[-E[b,q] for q in Q] for b in P]
    S = {b: len(E)+b for b in range(1,m-2)}
    for b,c,d,e in C(P,4):
        F.append([E[b,e],E[c,e],E[c,d],S[b]])
    for b,sb in S.items():
        for q in Q:
            for a in range(1,b):
                F.append([-sb,E[b,q],E[a,q]])
    if len(S)>4:
        F.extend(CardEnc.atmost(list(S.values()),bound=4,top_id=len(E)+m,
                                encoding=EncType.seqcounter).clauses)
    return n,E,F

limit = core_max.get(5,21)+4
print("Checked upper bound on prefix length from deletion:", min(limit,21), flush=True)
for m in range(21,8,-1):
    if m > limit:
        print("prefix", m, "excluded by checked core bound; Q placements",
              comb(24-m,3), flush=True)
        continue
    n,E,F = projection(m)
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        ans = timed_solve(s, 7)
        if ans is False:
            status, steps = check_rup(F, s.get_proof(), 12)
            print("prefix",m,"projection UNSAT",status,steps,flush=True)
            if status == 'checked':
                limit = min(limit,m-1)
        elif ans is True:
            pos = {x for x in s.get_model() if x>0}
            red = {ij for ij,i in E.items() if i in pos}
            z = counts(n,red)
            assert z == (0,0)
            print("prefix",m,"projection SAT; n",n,"counts",z,
                  "starts", starts(range(1,m+1),red),
                  "red mask",mask_of(n,red),flush=True)
            break
        else:
            print("prefix",m,"projection unknown; conflicts",s.accum_stats()['conflicts'],
                  flush=True)
```
