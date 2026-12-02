```python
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
pairs = list(combinations(V, 2))
packets = (("67",1),("34",3),("45",4),("24",1),("23",4),
           ("12",3),("13",1),("17",4),("56",4),("67",3))
types = [set(p) for p,m in packets for _ in range(m)]
E = [[0]*28 for _ in V]
r = [[0]*28 for _ in V]
seed = []
for q,(i,j) in enumerate(pairs,1):
    E[i][j] = E[j][i] = q
    r[i][j] = r[j][i] = int(types[i].isdisjoint(types[j]))
    seed.append(r[i][j])

sel = list(range(379,407))
card = CardEnc.atmost(sel,bound=5,encoding=EncType.seqcounter)
F,top = card.clauses,card.nv
for (i,j),bit in zip(pairs,seed):
    F.append([sel[i],sel[j],E[i][j] if bit else -E[i][j]])

seed_red = 0
for a,b,c,d in combinations(V,4):
    seed_red += r[a][b] & r[b][c] & r[c][d] & r[a][d]
    F.append([-E[a][b],-E[b][c],-E[c][d],-E[a][d]])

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
assert (seed_red,len(paths),extra) == (0,115,108782)

# U[t,i,j] allows skipping the opposite endpoint, or taking the blue
# edge ij and continuing inside. For t=8 forbid the take at every i,j.
U = {}
for t in range(1,9):
    for w in range(t,28):
        for i in range(28-w):
            j = i+w
            take = [E[i][j]]
            if t > 1:
                take.append(-U[t-1,i,j-1] if t%2 else -U[t-1,i+1,j])
            if t == 8:
                F.append(take)
                continue
            top += 1
            U[t,i,j] = top
            F.append(take+[top])
            if w > t:
                F.append([-(U[t,i+1,j] if t%2 else U[t,i,j-1]),top])

digest = sha256(f"p cnf {top} {len(F)}\n".encode())
for C in F:
    digest.update((" ".join(map(str,C))+" 0\n").encode())
cover = [sum(1<<p for p,P in enumerate(paths) if v in P) for v in V]
cases = [sum(1<<v for v in S) for S in combinations(V,5)
         if reduce(or_,(cover[v] for v in S),0) == (1<<115)-1]
assert len(cases) == 8541
by_v = [sum(1<<k for k,S in enumerate(cases) if S>>v&1) for v in V]
all_cases = (1<<len(cases))-1
all_v = (1<<28)-1

def intersects(K):
    return reduce(or_,(by_v[v] for v in V if K>>v&1),0)

def freeze(K):
    return [-sel[v] for v in V if K>>v&1]

print("budget 5; exact-size hitting sets",len(cases),"CNF",top,len(F),
      "SHA256",digest.hexdigest(),flush=True)

live = all_cases
cores = []
with Glucose4(bootstrap_with=F,with_proof=True) as g:
    trace = os.fdopen(os.dup(g.prfile.fileno()),"rb")
    g.set_phases([q if bit else -q for q,bit in enumerate(seed,1)])
    timer = Timer(max(0.1,285-(monotonic()-start)),g.interrupt)
    timer.daemon = True
    timer.start()
    try:
        while live and monotonic()-start < 285:
            idx = (live & -live).bit_length()-1
            S = cases[idx]
            ass = freeze(all_v ^ S)
            ans = g.solve_limited(assumptions=ass,expect_interrupt=True)
            if ans is None:
                break
            if ans:
                pos = set(g.get_model())
                selected = {v for v in V if sel[v] in pos}
                bits = "".join("1" if q in pos else "0" for q in range(1,379))
                assert len(selected)<=5 and all(S>>v&1 for v in selected)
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
                      "lex bits 1=red",bits,"red",nr,"/",comb(28,4),
                      "blue",nb,"/",comb(28,9),flush=True)
                raise SystemExit
            core = set(g.get_core() or [])
            assert core <= set(ass)
            K = sum(1<<(-lit-sel[0]) for lit in core)
            cores.append(K)
            live &= intersects(K)
            assert not (live>>idx&1)
            if len(cores)%250 == 0:
                print("cores",len(cores),"remaining",live.bit_count(),flush=True)
    finally:
        timer.cancel()
    print("solver cores",len(cores),"remaining",live.bit_count(),
          "elapsed",round(monotonic()-start,2),"stats",g.accum_stats(),flush=True)

# The checker never calls solve(). No assumption-dependent clause is
# imported unless it passes RUP on the unconditioned formula.
trace.seek(0)
accepted = skipped = checked_cores = 0
proof_hash = sha256()
cover_hash = sha256()
unchecked = all_cases
with Minisat22(bootstrap_with=F) as ck, trace:
    for line in trace:
        if line.startswith(b"d ") or not line.strip():
            continue
        row = list(map(int,line.split()))
        assert row[-1]==0 and all(0<abs(x)<=top for x in row[:-1])
        C = row[:-1]
        if ck.propagate(assumptions=[-x for x in C])[0]:
            skipped += 1
            continue
        accepted += 1
        proof_hash.update(line)
        if not C or not ck.add_clause(C,no_return=False):
            unchecked = 0
            break
    for K in cores:
        if not unchecked:
            break
        if not ck.propagate(assumptions=freeze(K))[0]:
            checked_cores += 1
            cover_hash.update(K.to_bytes(4,"little"))
            unchecked &= intersects(K)
    rest = unchecked & ~live
    while rest and monotonic()-start < 296:
        bit = rest & -rest
        K = all_v ^ cases[bit.bit_length()-1]
        if not ck.propagate(assumptions=freeze(K))[0]:
            unchecked ^= bit
            cover_hash.update(K.to_bytes(4,"little"))
        rest ^= bit
print("independently excluded",len(cases)-unchecked.bit_count(),"/",len(cases),
      "checked cores",checked_cores,"RUP additions",accepted,"skipped",skipped,
      "RUP SHA256",proof_hash.hexdigest(),"cover SHA256",cover_hash.hexdigest(),
      "elapsed",round(monotonic()-start,2),flush=True)
```
