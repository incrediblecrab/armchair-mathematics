```python
from itertools import combinations
from math import comb
from time import monotonic
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import gzip
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
N = 26
pairs = list(combinations(range(N), 2))
E = {p: i for i, p in enumerate(pairs, 1)}  # positive = red

def enumerate_copies(R):
    n = len(R)
    nr = nb = tr = tb = 0
    for a,b,c,d,e,f,g in combinations(range(n), 7):
        tr += 1
        nr += R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g]
    for a,b,c,d,e in combinations(range(n), 5):
        tb += 1
        nb += not (R[a][e] or R[b][e] or R[b][d] or R[c][d])
    assert (tr,tb) == (comb(n,7),comb(n,5))
    return (nr,tr), (nb,tb)

# Rebuild the 25-vertex witness. The diagonal is blue for making a blue twin.
Q = [list(range(i,i+4)) for i in range(2,22,4)]
blue = set()
for block in [[0,1], *Q, [22,23,24]]:
    blue.update(combinations(block,2))
blue.update((0,j) for j in Q[0][:3])
for A,B in zip(Q,Q[1:]):
    blue.update((A[-1],j) for j in B[:3])
blue.update((i,j) for i in [0,1] for j in [22,23,24] if (i,j)!=(0,24))
blue.update((B[2],24) for B in Q)
blue.add((Q[-1][-1],24))
base = [[i != j and (min(i,j),max(i,j)) not in blue for j in range(25)] for i in range(25)]
lower = enumerate_copies(base)
print("25-vertex enumeration (copies, tuples):", lower, flush=True)
assert lower == ((0,480700),(0,53130))

# Rank initial phases only. No edge of any extension is asserted in the CNF.
hints = []
for twin in range(25):
    v = list(range(25))
    v.insert(twin,twin)
    R = [[base[i][j] for j in v] for i in v]
    nb = sum(not (R[a][e] or R[b][e] or R[b][d] or R[c][d])
             for a,b,c,d,e in combinations(range(N),5))
    hints.append((nb,twin,[E[i,j] if R[i][j] else -E[i,j] for i,j in pairs]))
hints.sort()
print("Blue AP5 counts for blue-twin hints (count, original 1-based vertex):",
      [(v,i+1) for v,i,_ in hints], flush=True)

F = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv

def either(x,y):
    z = fresh()
    F.extend([[-x,z],[-y,z],[x,y,-z]])
    return z

# P[b,e]: e has a blue predecessor strictly before b.
# S[b,d]: d has a blue predecessor strictly between b and d.
P, S = {}, {}
for e in range(4,N):
    for b in range(1,e-2):
        x = -E[b-1,e]
        P[b,e] = x if b == 1 else either(P[b-1,e],x)
for d in range(3,N-1):
    for b in range(d-2,0,-1):
        x = -E[b+1,d]
        S[b,d] = x if b == d-2 else either(S[b+1,d],x)
for b in range(1,N-3):
    for d in range(b+2,N-1):
        for e in range(d+1,N):
            F.append([E[b,d],E[b,e],-S[b,d],-P[b,e]])
nblue = len(F)

# A real t-vertex red path forces its flag by induction. Conversely, setting
# exactly the flags for actual paths satisfies propagation in every avoider.
for s in range(N-6):
    prev = {j:E[s,j] for j in range(s+1,N-5)}
    for t in range(3,8):
        cur = {}
        for j in range(s+t-1,N-(7-t)):
            z = cur[j] = fresh()
            for i in range(s+t-2,j):
                F.append([-prev[i],-E[i,j],z])
            if t == 7:
                F.append([-z,-E[s,j]])
        prev = cur

def dimacs_line(c):
    return " ".join(map(str, (*c,0))) + "\n"

cnf = (f"p cnf {nv} {len(F)}\n" + "".join(map(dimacs_line,F))).encode()
print("Free edges, variables, blue clauses, red clauses, CNF SHA256:",
      len(E),nv,nblue,len(F)-nblue,sha256(cnf).hexdigest(), flush=True)

with Glucose4(bootstrap_with=F, with_proof=True) as solver:
    result = None
    rounds = 0
    while result is None and monotonic()-start < 215:
        if rounds < 3:
            solver.set_phases(hints[rounds][2])
        solver.conf_budget(6000 if rounds < 3 else 20000)
        result = solver.solve_limited()
        rounds += 1
    print("Unrestricted result:", result, "rounds:", rounds,
          "solver statistics:", solver.accum_stats(), flush=True)
    if result is True:
        model = set(solver.get_model())
        bits = "".join("1" if E[p] in model else "0" for p in pairs)
        R = [[False]*N for _ in range(N)]
        for (i,j),bit in zip(pairs,bits):
            R[i][j] = R[j][i] = bit == "1"
        counts = enumerate_copies(R)
        print("Lexicographic i<j, 1=red:",bits)
        print("26-vertex independent enumeration (copies, tuples):",counts,flush=True)
        assert counts == ((0,657800),(0,65780))
    elif result is False:
        proof = solver.get_proof()

if result is False:
    folder = Path(mkdtemp(prefix="mc7-ap5-"))
    with gzip.open(folder/"input.cnf.gz","wb") as out:
        out.write(cnf)
    with gzip.open(folder/"proof.drup.gz","wt") as out:
        for line in proof:
            out.write(line+"\n")
    print("Certificate directory:",folder,"raw trace lines:",len(proof),flush=True)

    # Independent RUP replay: no solve calls, no assumptions about a colouring.
    # Ignoring deletions is sound: propagation checks use only input clauses
    # and additions already verified to be entailed by those clauses.
    digest = sha256()
    checked = 0
    empty = False
    with Minisat22(bootstrap_with=F) as checker:
        for line in proof:
            fields = line.split()
            if not fields or fields[0] == "d":
                continue
            assert fields[-1] == "0"
            c = list(map(int,fields[:-1]))
            consistent,_ = checker.propagate(assumptions=[-x for x in c])
            if consistent:
                raise RuntimeError(f"Unverified RUP addition {checked+1}: {c}")
            checked += 1
            digest.update(dimacs_line(c).encode())
            if not c:
                empty = True
                break
            if not checker.add_clause(c,no_return=False):
                # The verified addition already gives a root-level conflict.
                digest.update(b"0\n")
                checked += 1
                empty = True
                break
        if not empty:
            consistent,_ = checker.propagate()
            assert not consistent, "No independently verified final contradiction"
            digest.update(b"0\n")
            checked += 1
    print("RUP verified through empty; additions including empty:",checked,
          "checked-prefix SHA256:",digest.hexdigest(),flush=True)
```
