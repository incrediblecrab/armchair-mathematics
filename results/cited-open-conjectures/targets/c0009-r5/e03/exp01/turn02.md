```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import shutil
import subprocess
import numpy as np
from pysat.solvers import MapleChrono, Minisat22

start = monotonic()
w = "000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
assert len(w) == 351 and w.count("1") == 199
n = 28
pairs = list(combinations(range(n), 2))
ii, jj = np.array(pairs).T
upper = np.triu(np.ones((n,n), dtype=np.int64), 1)
old = np.zeros((27,27), dtype=np.int64)
for (i,j), bit in zip(combinations(range(27), 2), w, strict=True):
    old[i,j] = old[j,i] = int(bit)
labels = list(range(8)) + list(range(7,27))
initial = np.triu(old[np.ix_(labels,labels)], 1)

def before(a, axis):
    return a.cumsum(axis=axis) - a

def after(a, axis):
    return a.sum(axis=axis, keepdims=True) - a.cumsum(axis=axis)

def evaluate(B, gradient=False):
    red = upper - B
    L = R = red
    layers = []
    for k in range(3,10):
        u, v = after(R,0), before(L,1)
        if gradient:
            layers.append((u,v))
        L, R = red*u, red*v
    b2 = B @ B
    b3 = b2 @ B
    counts = int(L.sum()), int(R.sum()), int((B*b3).sum())
    if not gradient:
        return counts
    # Each forbidden-copy monomial uses each edge at most once.
    # Its derivative therefore gives the exact one-edge flip difference.
    dl = dr = np.ones_like(B)
    gr = np.zeros_like(B)
    for u,v in reversed(layers):
        gr += dl*u + dr*v
        dl, dr = after(dr*red,1), before(dl*red,0)
    gr += dl + dr
    gb = b3 + B @ b2.T + B.T @ B @ B.T + b2.T @ B
    delta = (1-2*B[ii,jj]) * (gb[ii,jj] - gr[ii,jj])
    return counts, delta

def direct(B):
    A = (B+B.T).tolist()
    left = right = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        left += not (A[a][i] or A[i][b] or A[b][h] or A[h][c] or
                     A[c][g] or A[g][d] or A[d][f] or A[f][e])
        right += not (A[i][a] or A[a][h] or A[h][b] or A[b][g] or
                      A[g][c] or A[c][f] or A[f][d] or A[d][e])
    cycles = sum(A[i][j] and A[j][k] and A[k][l] and A[i][l]
                 for i,j,k,l in combinations(range(n),4))
    return left,right,cycles

def bits(B):
    return "".join(map(str,B[ii,jj].tolist()))

counts, delta = evaluate(initial, True)
assert counts == (4,2,0)
for t,(i,j) in enumerate(pairs):
    trial = initial.copy()
    trial[i,j] ^= 1
    assert sum(evaluate(trial)) == sum(counts) + delta[t]

# Refine the branching phases, never the constraints. The walk can flip
# any edge; every state is scored by its exact number of forbidden copies.
rng = np.random.default_rng(947)
best, best_counts = initial.copy(), counts
best_score = sum(counts)
walks = steps = 0
until = monotonic() + 38
while best_score and monotonic() < until:
    B = best.copy() if walks % 4 else initial.copy()
    tabu = np.zeros(len(pairs), dtype=int)
    walks += 1
    for step in range(180):
        counts, delta = evaluate(B, True)
        steps += 1
        score = sum(counts)
        if score < best_score:
            best, best_counts, best_score = B.copy(), counts, score
            print("improved hint at step",steps,"counts",counts,flush=True)
        if not best_score or monotonic() >= until:
            break
        allowed = (tabu <= step) | (score + delta < best_score)
        moves = np.flatnonzero(allowed)
        if walks > 1 and step < walks % 7:
            pool = moves[np.argsort(delta[moves], kind="stable")[:16]]
        else:
            pool = moves[delta[moves] == delta[moves].min()]
        t = int(rng.choice(pool))
        B[ii[t],jj[t]] ^= 1
        tabu[t] = step + int(rng.integers(6,15))

cert = direct(best)
assert cert == best_counts
print("hint walks",walks,"states",steps,"direct counts (left,right,blue cycle)",cert,
      "subsets checked",comb(n,9),comb(n,4),"blue edges",int(best.sum()),flush=True)
print("best hint lex bits (1 blue):",bits(best),flush=True)

edge = {ij:t for t,ij in enumerate(pairs,1)}
top = len(edge)
F = []
phases = [x if best[i,j] else -x for (i,j),x in edge.items()]
flag = {}
for (i,j),x in edge.items():
    flag[2,i,j,0] = flag[2,i,j,1] = -x
red = upper-best
L = R = red
for k in range(3,10):
    L,R = red*after(R,0), red*before(L,1)
    for i,j in pairs:
        if j-i < k-1:
            continue
        for side,actual in enumerate((L[i,j],R[i,j])):
            top += 1
            flag[k,i,j,side] = top
            phases.append(top if actual and k<9 else -top)
            if k == 9:
                F.append([-top])
        for h in range(i+1,j-k+3):
            F.append([edge[i,j],-flag[k-1,h,j,1],flag[k,i,j,0]])
        for h in range(i+k-2,j):
            F.append([edge[i,j],-flag[k-1,i,h,0],flag[k,i,j,1]])
for i,j,k,l in combinations(range(n),4):
    F.append([-edge[i,j],-edge[j,k],-edge[k,l],-edge[i,l]])
assert (len(edge),top,len(F)) == (378,4270,53767)
assert all(abs(c[0])>378 for c in F if len(c)==1)

with MapleChrono(bootstrap_with=F, with_proof=True) as s:
    s.set_phases(phases)
    t0 = monotonic()
    res = None
    while res is None and monotonic()-t0 < 200:
        s.conf_budget(20000)
        res = s.solve_limited()  # No assumptions, including after restarts.
    print("MapleChrono unrestricted result",res,"seconds",round(monotonic()-t0,2),
          "stats",s.accum_stats(),flush=True)
    if res is True:
        model = set(s.get_model())
        B = np.zeros_like(best)
        for (i,j),x in edge.items():
            assert (x in model) != (-x in model)
            B[i,j] = int(x in model)
        print("SAT lex bits (1 blue):",bits(B),flush=True)
        cert = direct(B)
        print("blue edges",int(B.sum()),"direct counts",cert,
              "subsets checked",comb(n,9),comb(n,4),flush=True)
        assert cert == (0,0,0)
    elif res is None:
        print("TIMEOUT; no UNSAT conclusion.",flush=True)
    else:
        folder = Path(mkdtemp(prefix="palt9-cmon4-k28-"))
        cnf, proof = folder/"instance.cnf", folder/"proof.drup"
        with cnf.open("w") as f:
            print("p cnf",top,len(F),file=f)
            for c in F:
                print(*c,0,file=f)
        with proof.open("wb") as f:
            s.prfile.seek(0)
            shutil.copyfileobj(s.prfile,f)
        print("UNSAT artifacts",folder,"proof bytes",proof.stat().st_size,flush=True)
        checker = shutil.which("drat-trim")
        if checker:
            try:
                p = subprocess.run([checker,str(cnf),str(proof)],capture_output=True,
                                   timeout=max(1,282-(monotonic()-start)))
                print("proof verified:",p.returncode==0 and b"s VERIFIED" in p.stdout,
                      "checker output tail",p.stdout[-500:])
            except subprocess.TimeoutExpired:
                print("Proof retained; checking timed out.")
        else:
            verified = False
            with Minisat22(bootstrap_with=F) as ck, proof.open("rb") as f:
                for lineno,line in enumerate(f,1):
                    if monotonic()-start > 282:
                        print("Check timed out at line",lineno)
                        break
                    fields = line.split()
                    if not fields or fields[0] == b"d":
                        continue
                    assert fields[-1] == b"0", ("unexpected proof format",lineno)
                    c = list(map(int,fields[:-1]))
                    ok,_ = ck.propagate(assumptions=[-lit for lit in c])
                    if ok:
                        print("Addition not verified by RUP at line",lineno)
                        break
                    if not c:
                        verified = True
                        break
                    ck.add_clause(c)
            print("independent RUP check reached verified empty clause:",verified)
```
