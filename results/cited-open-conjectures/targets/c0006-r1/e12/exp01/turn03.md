```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

job = Path(mkdtemp(prefix="mc4-ap9-cubes-", dir=".")).resolve() / "repair.py"
job.write_text(r'''
from itertools import combinations
from functools import reduce
from operator import or_
from hashlib import sha256
from math import comb
from threading import Timer
from time import monotonic
import os
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
pairs = list(combinations(V,2))
packets = (("67",1),("34",3),("45",4),("24",1),("23",4),
           ("12",3),("13",1),("17",4),("56",4),("67",3))
types = [set(p) for p,m in packets for _ in range(m)]
seed = [int(types[i].isdisjoint(types[j])) for i,j in pairs]
E = [[0]*28 for _ in V]
r = [[0]*28 for _ in V]
for q,((i,j),bit) in enumerate(zip(pairs,seed),1):
    E[i][j] = E[j][i] = q
    r[i][j] = r[j][i] = bit
sel = list(range(379,407))
card = CardEnc.atmost(sel,bound=budget,encoding=EncType.seqcounter)
F,top = card.clauses,card.nv
for (i,j),bit in zip(pairs,seed):
    F.append([sel[i],sel[j],E[i][j] if bit else -E[i][j]])

seed_red = 0
for a,b,c,d in combinations(V,4):
    seed_red += r[a][b] & r[b][c] & r[c][d] & r[a][d]
    F.append([-E[a][b],-E[b][c],-E[c][d],-E[a][d]])

# Redundant direct AP clauses make propagation stronger under frozen edges.
# Include paths with zero, one, or two consecutive red traversal edges.
near = {0} | {1<<k for k in range(8)} | {3<<k for k in range(7)}
paths = []
extra = 0
for a,b,c,d,e,f,g,h,i in combinations(V,9):
    mask = (r[a][i] | r[b][i]<<1 | r[b][h]<<2 | r[c][h]<<3 |
            r[c][g]<<4 | r[d][g]<<5 | r[d][f]<<6 | r[e][f]<<7)
    if mask in near:
        F.append([E[a][i],E[b][i],E[b][h],E[c][h],
                  E[c][g],E[d][g],E[d][f],E[e][f]])
        extra += 1
        if not mask:
            P = (a,b,c,d,e,f,g,h,i)
            paths.append(P)
            F.append([sel[v] for v in P])
assert (seed_red,len(paths)) == (0,115)

# All AP9s, not just the near-seed ones. U[t,i,j] starts at j for
# odd t and at i for even t, taking t blue edges inside [i,j].
U = {}
for t in range(1,9):
    for w in range(t,28):
        for i in range(28-w):
            j = i+w
            take = [E[i][j]]
            if t>1:
                take.append(-U[t-1,i,j-1] if t%2 else -U[t-1,i+1,j])
            if t==8:
                F.append(take)
                continue
            top += 1
            U[t,i,j] = top
            F.append(take+[top])
            if w>t:
                F.append([-(U[t,i+1,j] if t%2 else U[t,i,j-1]),top])

def digest(rows):
    h = sha256(f"p cnf {top} {len(rows)}\n".encode())
    for row in rows:
        h.update((" ".join(map(str,row))+" 0\n").encode())
    return h.hexdigest()

cover = [sum(1<<j for j,P in enumerate(paths) if v in P) for v in V]
full = (1<<115)-1
cases = [sum(1<<v for v in S) for S in combinations(V,budget)
         if reduce(or_,(cover[v] for v in S),0)==full]
assert len(cases)=={3:0,4:354,5:8541}[budget]
by_v = [sum(1<<k for k,S in enumerate(cases) if S>>v&1) for v in V]
all_cases = (1<<len(cases))-1
def intersects(K):
    return reduce(or_,(by_v[v] for v in V if K>>v&1),0)
def assumptions(K):
    return [-sel[v] for v in V if K>>v&1]

print("budget",budget,"seed counts",seed_red,len(paths),"near clauses",extra,
      "exact-size hitting sets",len(cases),"CNF",top,len(F),digest(F),flush=True)

# Every smaller admissible set extends to one of these exact-size sets.
# For case S assume ONLY negative selectors outside S. An UNSAT core K
# then also excludes every other case disjoint from K.
live = all_cases
cores = []
calls = 0
with Glucose4(bootstrap_with=F,with_proof=True) as g:
    trace = os.fdopen(os.dup(g.prfile.fileno()),"rb")
    g.set_phases([q if bit else -q for q,bit in enumerate(seed,1)])
    timer = Timer(max(0.1,289-(monotonic()-start)),g.interrupt)
    timer.daemon = True
    timer.start()
    try:
        while live and monotonic()-start < 289:
            idx = (live & -live).bit_length()-1
            S = cases[idx]
            outside = ((1<<28)-1)^S
            calls += 1
            ans = g.solve_limited(assumptions=assumptions(outside),expect_interrupt=True)
            if ans is None:
                break
            if ans:
                model = set(g.get_model())
                bits = "".join("1" if q in model else "0" for q in range(1,379))
                selected = {v for v in V if sel[v] in model}
                assert len(selected)<=budget
                R = [[False]*28 for _ in V]
                for (i,j),old,bit in zip(pairs,seed,bits):
                    assert i in selected or j in selected or old==int(bit)
                    R[i][j] = R[j][i] = bit=="1"
                nr = sum(R[a][b] and R[b][c] and R[c][d] and R[d][a]
                         for a,b,c,d in combinations(V,4))
                nb = sum(not (R[a][i] or R[i][b] or R[b][h] or R[h][c] or
                              R[c][g] or R[g][d] or R[d][f] or R[f][e])
                         for a,b,c,d,e,f,g,h,i in combinations(V,9))
                assert nr==nb==0
                print("SAT selected (1-based)",sorted(v+1 for v in selected),
                      "lex red bits",bits,"red",nr,"/",comb(28,4),
                      "blue",nb,"/",comb(28,9),flush=True)
                raise SystemExit
            core = set(g.get_core() or [])
            assert core <= set(assumptions(outside))
            K = sum(1<<(-lit-sel[0]) for lit in core)
            cores.append(K)
            live &= intersects(K)
            if calls%500==0:
                print("calls",calls,"remaining",live.bit_count(),flush=True)
    finally:
        timer.cancel()
    print("SAT calls",calls,"remaining cases",live.bit_count(),"elapsed",
          round(monotonic()-start,2),"stats",g.accum_stats(),flush=True)

# Check independently. Only accept RUP additions against the unconditioned
# CNF. A core is counted only if its negative-selector assumptions then
# produce a unit-propagation conflict in this second solver.
trace.seek(0)
accepted = skipped = 0
h = sha256()
unchecked = all_cases
with Minisat22(bootstrap_with=F) as ck:
    global_conflict = False
    for line in trace:
        if not line.strip() or line.startswith(b"d "):
            continue
        row = list(map(int,line.split()))
        assert row[-1]==0 and all(0<abs(x)<=top for x in row[:-1])
        C = row[:-1]
        if ck.propagate(assumptions=[-x for x in C])[0]:
            skipped += 1
            continue
        accepted += 1
        h.update(line)
        if not C or not ck.add_clause(C,no_return=False):
            global_conflict = True
            break
    if global_conflict:
        unchecked = 0
    else:
        for K in cores:
            if not ck.propagate(assumptions=assumptions(K))[0]:
                unchecked &= intersects(K)
        # Full cases can still propagate even if a reduced core did not.
        rest = unchecked & ~live
        while rest and monotonic()-start < 296:
            bit = rest & -rest
            S = cases[bit.bit_length()-1]
            if not ck.propagate(assumptions=assumptions(((1<<28)-1)^S)) [0]:
                unchecked ^= bit
            rest ^= bit
trace.close()
print("independently excluded",len(cases)-unchecked.bit_count(),"/",len(cases),
      "RUP additions",accepted,"skipped",skipped,"RUP digest",h.hexdigest(),
      "elapsed",round(monotonic()-start,2),flush=True)
''')
print("Reusable job:", job, flush=True)
runpy.run_path(str(job), init_globals={"budget":4})
```
