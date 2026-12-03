```python
from itertools import combinations
from math import comb
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import hashlib, shutil, subprocess
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver, NoSuchSolverError

start = monotonic()
seed = [int(h,16) for h in
        "0 1 3 7 f 1f 3f 19 99 199 399 781 f99 908 3f80 7f80 ea00 1ed00 3e808 7e800 66 1fa000 300066 701066 ff2000 1f00066 3ff2000".split()]

def direct(rows):
    n = len(rows)
    r = [[(rows[max(i,j)] >> min(i,j)) & 1 for j in range(n)] for i in range(n)]
    blue = sum(not(r[a][b] or r[b][c] or r[c][d] or r[a][d])
               for a,b,c,d in combinations(range(n),4))
    lo = hi = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        if r[a][i]:
            lo += (r[i][b] and r[b][h] and r[h][c] and r[c][g]
                   and r[g][d] and r[d][f] and r[f][e])
            hi += (r[a][h] and r[h][b] and r[b][g] and r[g][c]
                   and r[c][f] and r[f][d] and r[d][e])
    print("K",n,"direct enumeration:",comb(n,9),"nine-sets,",comb(n,4),
          "four-sets; (low, high, blue) =", (lo,hi,blue),flush=True)
    assert (lo,hi,blue)==(0,0,0)

direct(seed)
n = 28
vertices = range(n)
edges = list(combinations(vertices,2))
R = {e:i for i,e in enumerate(edges,1)}
top = len(R)
cnf = []
def fresh():
    global top
    top += 1
    return top

# Exact endpoint-prefix ranks: a path starting at the left endpoint
# either skips the right endpoint or takes it and continues high-first.
T = {}
for d in range(1,n):
    for i in range(n-d):
        j = i+d
        for side in (0,1):
            skip = (i,j-1,0) if not side else (i+1,j,1)
            take = (i+1,j,1) if not side else (i,j-1,0)
            for t in range(2,min(8,d+1)+1):
                u = T[i,j,side,t] = fresh()
                h = T.get(skip+(t,))
                k = T.get(take+(t-1,))
                if h:
                    cnf.append([-h,u])
                if t>2:
                    assert k
                    cnf.extend([[-R[i,j],-k,u], [-u,k]+([h] if h else []),
                                [-u,T[i,j,side,t-1]]])
                else:
                    cnf.append([-R[i,j],u])
                cnf.append([-u,R[i,j]]+([h] if h else []))
            if d>=8:
                cnf.append([-R[i,j],-T[take+(8,)]])
print("exact-rank clauses",len(cnf),flush=True)

# For each chord, all common blue neighbors must be on the same side:
# one inside and one outside are exactly a sorted blue perimeter.
Q = {e:fresh() for e in edges}
for i,j,k in combinations(vertices,3):
    cnf.extend([[R[i,j],R[j,k],-Q[i,k]],
                [R[i,k],R[j,k], Q[i,j]],
                [R[i,j],R[i,k], Q[j,k]]])
for i,j,k,l in combinations(vertices,4):
    cnf.append([R[i,j],R[j,k],R[k,l],R[i,l]])

# Orient a blue edge i<j forward if Q[i,j], backward otherwise.
# Every blue triangle i<j<k is oriented i->j->k->i by the wedge
# clauses. Therefore each incoming or outgoing neighborhood is a
# red clique, and cannot have 9 members.
A = {}
for (i,j),r in R.items():
    u,v = A[i,j],A[j,i] = fresh(),fresh()
    q = Q[i,j]
    cnf.extend([[-u,-r],[-u,q],[r,-q,u],[-v,-r],[-v,-q],[r,q,v]])
for x in vertices:
    for group in ([A[x,y] for y in vertices if y!=x],
                  [A[y,x] for y in vertices if y!=x]):
        cap = CardEnc.atmost(lits=group,bound=8,top_id=top,encoding=EncType.seqcounter)
        top = cap.nv
        cnf.extend(cap.clauses)
print("unrestricted K28:",top,"variables,",len(cnf),"clauses",flush=True)

try:
    s = Solver(name="cadical195",bootstrap_with=cnf,with_proof=True)
    backend = "cadical195"
except NoSuchSolverError:
    s = Solver(name="g4",bootstrap_with=cnf,with_proof=True)
    backend = "g4"
print("proof-logging backend:",backend,flush=True)
# Start near a valid K27 coloring; these are phases, never assumptions.
def clone_edge(i,j):
    a,b = [x if x<=13 else x-1 for x in (i,j)]
    return a==b or (seed[b]>>a)&1
s.set_phases([r if clone_edge(i,j) else -r for (i,j),r in R.items()])
ans = None
while ans is None and monotonic()-start<257:
    s.conf_budget(18000)
    ans = s.solve_limited()
print("unrestricted K28 status",ans,"stats",s.accum_stats(),
      "elapsed",round(monotonic()-start,2),flush=True)
if ans is True:
    pos = set(s.get_model())
    rows = [sum(1<<i for i in range(j) if R[i,j] in pos) for j in vertices]
    print("red row masks:"," ".join(format(h,"x") for h in rows),flush=True)
    direct(rows)
elif ans is False:
    root = Path(mkdtemp(prefix="r94-k28-proof-"))
    f,p = root/"k28.cnf",root/"k28.drat"
    with f.open("w") as w:
        print("p cnf",top,len(cnf),file=w)
        for c in cnf:
            print(*c,0,file=w)
    with p.open("w") as w:
        for line in s.get_proof():
            print(line,file=w)
    for artifact in (f,p):
        with artifact.open("rb") as h:
            print(artifact,artifact.stat().st_size,hashlib.file_digest(h,"sha256").hexdigest(),flush=True)
    checker = shutil.which("drat-trim")
    if checker:
        try:
            v = subprocess.run([checker,str(f),str(p)],capture_output=True,
                               timeout=max(1,289-(monotonic()-start)))
            print("DRAT checker",v.returncode,v.stdout[-800:],flush=True)
        except subprocess.TimeoutExpired:
            print("DRAT check timed out; no checked upper bound",flush=True)
    else:
        print("No DRAT checker available; no checked upper bound",flush=True)
s.delete()
```
