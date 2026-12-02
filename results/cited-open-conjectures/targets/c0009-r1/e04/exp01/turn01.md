```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from hashlib import sha256
import gzip
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="anchor74-", dir="."))
print("artifacts", out, flush=True)

def counts(blue, n):
    def red_path(p):
        return all(tuple(sorted(e)) not in blue for e in zip(p, p[1:]))
    d = f = c = 0
    for s in combinations(range(n), 7):
        p = [s[i] for i in (0, 6, 1, 5, 2, 4, 3)]
        q = [s[i] for i in (6, 0, 5, 1, 4, 2, 3)]
        d += red_path(p)
        f += red_path(q)
    for i, j, k, l in combinations(range(n), 4):
        c += all(e in blue for e in ((i,j), (j,k), (k,l), (i,l)))
    return d, f, c

U = ("000011","001111","111111","111111")
V = ("111111","110111","001111","001111","000011","000001")
W = ("1111","1111","1110","1110","1100","1100")
seed = set()
for M, a, b in ((U,0,4),(V,4,10),(W,10,16)):
    seed.update((a+i,b+j) for i,row in enumerate(M) for j,ch in enumerate(row) if ch == "1")
seed.update((i,j) for i in range(4) for j in range(10,16))
seed.update((i,j) for i in range(4,10) for j in range(16,20))
seed.update((i,16+j) for i in range(4) for j in range(4)
            if not any(U[i][u] == V[u][v] == W[v][j] == "1"
                       for u in range(6) for v in range(6)))
seed_counts = counts(seed, 20)
print("K20 blue edges, direct/reflected/cycle counts:", len(seed), seed_counts, flush=True)
assert seed_counts == (0,0,0)

n = 21
F = []
nv = 0
def var():
    global nv
    nv += 1
    return nv
B = {e:var() for e in combinations(range(n),2)}

# H[i,j,t,s]: there is an inward red alternating path of order t in
# [i,j] starting at i (s=0) or j (s=1). Only lower implications are
# needed: actual paths force flags, and actual-path flags extend any coloring.
H = {}
for gap in range(1,n):
    for i in range(n-gap):
        j = i+gap
        for t in range(2,min(7,gap+1)+1):
            for s in (0,1):
                dest = [] if t == 7 else [var()]
                if dest:
                    H[i,j,t,s] = dest[0]
                    if t > 2:
                        F.append([-dest[0], H[i,j,t-1,s]])
                ii, jj = (i,j-1) if s == 0 else (i+1,j)
                if (ii,jj,t,s) in H:
                    F.append([-H[ii,jj,t,s]] + dest)
                guard = [] if t == 2 else [-H[i+1,j,t-1,1] if s == 0 else -H[i,j-1,t-1,0]]
                F.append([B[i,j]] + guard + dest)

# T[i,k] is exactly "some increasing blue two-edge path from i to k".
T = {}
for i,k in combinations(range(n),2):
    if k-i < 2:
        continue
    h = T[i,k] = var()
    ws = []
    for j in range(i+1,k):
        w = var()
        ws.append(w)
        a,b = B[i,j],B[j,k]
        F.extend(([-w,a],[-w,b],[-a,-b,w],[-w,h]))
    F.append([-h]+ws)

for i,j,k,l in combinations(range(n),4):
    F.append([-B[i,j],-B[j,k],-B[k,l],-B[i,l]])
for i,j,k in combinations(range(n),3):
    if (i,j) in T:
        F.append([-T[i,j],-B[j,k],-B[i,k]])
    if (j,k) in T:
        F.append([-B[i,j],-T[j,k],-B[i,k]])

cases = [(x,y,z,s) for x,y,z in combinations(range(n),3)
         if y-x >= 2 and z-y >= 2 for s in (1,-1)]
def assumptions(case):
    x,y,z,s = case
    return [T[x,y],T[y,z],s*B[x,z]]
assert len(cases) == 1938
with gzip.open(out/"base.cnf.gz","wt") as fp:
    fp.write(f"p cnf {nv} {len(F)}\n")
    for cl in F:
        fp.write(" ".join(map(str,cl))+" 0\n")
with (out/"branches.txt").open("w") as fp:
    for case in cases:
        print(*case,*assumptions(case),file=fp)
print("base variables/clauses, branches:", nv,len(F),len(cases),flush=True)

# Keep learned clauses across anchors; UNKNOWN is never counted as UNSAT.
sol = Glucose4(bootstrap_with=F, with_proof=True)
pending = sorted(cases, key=lambda a:(a[2]-a[0],a[1],a[0],-a[3]))
done = set()
for budget in (120,450,1800,7200,28800,115200):
    nxt = []
    for ix,case in enumerate(pending):
        if monotonic()-start > 184:
            nxt.extend(pending[ix:])
            break
        sol.conf_budget(budget)
        result = sol.solve_limited(assumptions=assumptions(case))
        if result is True:
            pos = set(sol.get_model())
            blue = {e for e,v in B.items() if v in pos}
            cert = counts(blue,n)
            x,y,z,s = case
            L = [u for u in range(x+1,y) if (x,u) in blue and (u,y) in blue]
            R = [v for v in range(y+1,z) if (y,v) in blue and (v,z) in blue]
            print("SAT",case,"L,R",L,R,"blue edges",sorted(blue),"counts",cert,flush=True)
            assert cert == (0,0,0) and L and R and (((x,z) in blue) == (s == 1))
            raise SystemExit
        if result is False:
            done.add(case)
        else:
            nxt.append(case)
    pending = nxt
    print("budget",budget,"UNSAT by closing sign",dict(Counter(c[3] for c in done)),
          "remaining",len(pending),"conflicts",sol.accum_stats()["conflicts"],
          "seconds",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start > 184:
        break

# Check global RUP additions in a separate solver, ignoring deletions.
# An assumption-specific empty clause is not trusted. Each branch must
# produce its own unit-propagation conflict using only checked clauses.
raw = sol.get_proof()
sol.delete()
check = Minisat22(bootstrap_with=F)
good = skipped = 0
inconsistent = False
digest = sha256()
with gzip.open(out/"checked.rup.gz","wt") as fp:
    for line in raw:
        if inconsistent or monotonic()-start > 279:
            break
        if not line or line.startswith("d"):
            continue
        cl = list(map(int,line.split()))
        assert cl.pop() == 0
        ok,_ = check.propagate(assumptions=[-v for v in cl])
        if ok:
            skipped += 1
            continue
        good += 1
        digest.update((line+"\n").encode())
        fp.write(line+"\n")
        inconsistent = not check.add_clause(cl,no_return=False)
verified = []
for case in cases:
    if inconsistent or not check.propagate(assumptions=assumptions(case))[0]:
        verified.append(case)
check.delete()
with (out/"verified.txt").open("w") as fp:
    for case in verified:
        print(*case,file=fp)
left = [c for c in cases if c not in set(verified)] if len(verified)<len(cases) else []
print("trace lines",len(raw),"RUP additions checked",good,"skipped non-RUP",skipped,
      "global UP contradiction",inconsistent,"checked trace sha256",digest.hexdigest())
print("independently verified by closing sign (+1 blue, -1 red):",dict(Counter(c[3] for c in verified)))
print("unverified by (middle,sign):",sorted(Counter((c[1],c[3]) for c in left).items()))
print("first unverified:",left[:12],"seconds",round(monotonic()-start,1),flush=True)
```
