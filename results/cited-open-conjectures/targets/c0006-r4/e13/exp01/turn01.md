```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc8-ap6-"))
source = r'''
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
import gzip
from pysat.solvers import Glucose4

N = 38
V = range(N)
pairs = list(combinations(V, 2))
E = [[0]*N for _ in V]
for i, (a,b) in enumerate(pairs, 1):
    E[a][b] = E[b][a] = i
T = len(pairs) + 1

class Formula:
    def __init__(self, base=None):
        self.n = T if base is None else base.n
        self.c = [[T]] if base is None else base.c.copy()

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        if T not in lits:
            self.c.append([x for x in lits if x != -T])

    def prefixes(self, xs, cap, upper=False):
        # row[h] iff the prefix contains at least h true literals.
        rows = [[T] + [-T]*cap]
        for i,x in enumerate(xs, 1):
            old = rows[-1]
            new = [T] + [-T]*cap
            if upper:
                self.add(-old[cap], -x)
            for h in range(1, min(i,cap)+1):
                y = new[h] = self.var()
                self.add(-old[h], y)
                self.add(-old[h-1], -x, y)
                self.add(-y, old[h], old[h-1])
                self.add(-y, old[h], x)
            rows.append(new)
        return rows

def global_formula():
    f = Formula()

    # Each state says that an alternating blue traversal of the given
    # length can extend to this interval if its edge is blue.
    prev = {(i,j):T for i,j in pairs}
    for length in range(1,5):
        nxt = {}
        for v in V:
            seq = ([(i,v) for i in range(v)] if length % 2
                   else [(v,j) for j in range(N-1,v,-1)])
            seen = -T
            for i,j in seq:
                nxt[i,j] = seen
                z = f.var()
                f.add(-seen, z)
                f.add(-prev[i,j], E[i][j], z)
                seen = z
        prev = nxt
    for i,j in pairs:
        f.add(-prev[i,j], E[i][j])

    # Exact-length increasing red paths, with a separate closing edge.
    P = {(i,j):E[i][j] for i,j in pairs}
    for size in range(3,8):
        Q = {}
        for i,j in pairs:
            if j-i < size-1:
                continue
            z = Q[i,j] = f.var()
            for h in range(i+size-2,j):
                f.add(-P[i,h], -E[h][j], z)
        P = Q
    for (i,h),z in P.items():
        for j in range(h+1,N):
            f.add(-z, -E[h][j], -E[i][j])

    # Seed with actual cycle clauses, not a restriction to band colourings.
    for q in combinations(range(N-4*7),8):
        v = [x+4*t for t,x in enumerate(q)]
        f.add(*[-E[v[t-1]][v[t]] for t in range(8)])

    excess = []
    d8 = []
    for v in V:
        row = f.prefixes([-E[v][w] for w in V if w != v],10)[-1]
        f.add(row[7])
        d8.append(row[8])
        excess.extend(row[8:11])
    # Truncating each excess at 3 only weakens the valid bound of 18.
    f.add(-f.prefixes(excess,19)[-1][19])

    # Extra propagation implied by the saturated ranks. In a full anchor's
    # neighbourhood the forward and backward longest-path ranks sum to 7
    # at each vertex: each has distribution 5,5,5,5,5,5 and their sum is
    # pointwise <=7. An outside vertex must meet every rank by a red edge
    # (otherwise blue K6). If it has red links on both sides, let r be the
    # maximum earlier linked rank and s the minimum later linked rank.
    # If s>r+1 a rank is missed; otherwise joining the corresponding prefix
    # and suffix through the outsider gives 7 vertices, trimming at the
    # ends if necessary. The anchor then closes a red MC8.
    # Thus for a blue pair with a full endpoint, one open arc has no common
    # red neighbour. Neither the colour nor the choice of arc is prescribed.
    for a,b in pairs:
        if b == a+1 or (a == 0 and b == N-1):
            continue
        left,right = f.var(),f.var()
        for w in V:
            if w != a and w != b:
                f.add(-E[a][w], -E[b][w], left if a<w<b else right)
        for v in (a,b):
            f.add(E[a][b], d8[v], -left, -right)
    return f,d8

def ranks(f,a):
    order = [(a+j)%N for j in range(1,N)]
    q,ge = {},{}
    for v in order:
        e = E[a][v]
        q[v] = [f.var() for _ in range(6)]
        f.add(-e,*q[v])
        for x in q[v]:
            f.add(-x,e)
        for x,y in combinations(q[v],2):
            f.add(-x,-y)
        ge[v] = [e] + [f.var() for _ in range(4)] + [q[v][5]]
        for r in range(1,5):
            f.add(-q[v][r],ge[v][r])
            f.add(-ge[v][r+1],ge[v][r])
            f.add(-ge[v][r],q[v][r],ge[v][r+1])
    counts = []
    for r in range(6):
        rows = f.prefixes([q[v][r] for v in order],5,upper=True)
        f.add(rows[-1][5])
        if r:
            # If a prefix has more rank-r than rank-(r-1) vertices, its
            # rank-r vertices and the remaining rank-(r-1) form a blue K6.
            for old,new in zip(counts[-1],rows):
                for h in range(1,6):
                    f.add(-new[h],old[h])
        counts.append(rows)
    for u,v in combinations(order,2):
        for r in range(6):
            f.add(-E[u][v],-ge[u][r],-q[v][r])
    return order,q,counts

def branch(base,d8,s):
    f = Formula(base)
    a = 2*s
    # Disjoint, exhaustive branches: s is the FIRST pair with two full
    # endpoints. No unit clause sets the colour of the pair.
    for h in range(s):
        f.add(d8[2*h],d8[2*h+1])
    for v in (a,a+1):
        f.add(-d8[v])
        ranks(f,v)
    return f

def count_mask(mask):
    R = [[False]*N for _ in V]
    for t,(i,j) in enumerate(pairs):
        R[i][j] = R[j][i] = bool((mask>>t)&1)
    cycles = 0
    for a in V:
        p = [int(j>a and R[a][j]) for j in V]
        for size in range(3,9):
            p = [sum(p[h] for h in range(a+1,j) if R[h][j]) for j in V]
        cycles += sum(p[j] for j in range(a+1,N) if R[a][j])
    paths = sum(not (R[a][f] or R[f][b] or R[b][e] or R[e][c] or R[c][d])
                for a,b,c,d,e,f in combinations(V,6))
    return cycles,paths

def run(work):
    start = monotonic()
    base,d8 = global_formula()
    print("base variables/clauses",base.n,len(base.c),flush=True)
    order = [18,0,17,1,16,2,15,3,14,4,13,5,12,6,11,7,10,8,9]
    status = {}
    for idx,s in enumerate(order):
        f = branch(base,d8,s)
        with Glucose4(bootstrap_with=f.c,with_proof=True) as sol:
            sol.set_phases([E[a][b] if b-a>=5 else -E[a][b] for a,b in pairs])
            budget = max(0.1,min(12,(270-(monotonic()-start))/(19-idx)-0.25))
            timer = Timer(budget,sol.interrupt)
            timer.start()
            try:
                ans = sol.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            stats = sol.accum_stats()
            endpoints = (2*s+1,2*s+2)
            if ans is True:
                positive = set(x for x in sol.get_model() if x>0)
                mask = sum(1<<i for i in range(len(pairs)) if i+1 in positive)
                counts = count_mask(mask)
                print("independent red MC8 / blue AP6 counts:",counts,
                      "tuple totals:",comb(N,8),comb(N,6),flush=True)
                assert counts == (0,0), "model failed independent check"
                print("VERIFIED",endpoints,"red edges",mask.bit_count(),
                      "red mask, lex pairs from bit 0:",format(mask,"x"),flush=True)
                return
            if ans is False:
                proof = sol.get_proof()
                with gzip.open(work/("branch-%02d.drat.gz"%s),"wt") as fd:
                    fd.writelines(x+"\n" for x in proof)
                status[s] = "UNSAT, trace saved for checking"
            else:
                status[s] = "UNKNOWN"
            print(endpoints,status[s],"conflicts",stats["conflicts"],
                  "vars/clauses",f.n,len(f.c),flush=True)
    print("solver-UNSAT branches",sorted(s+1 for s in status if status[s]!="UNKNOWN"),
          "unresolved",sorted(s+1 for s in status if status[s]=="UNKNOWN"),flush=True)
'''
module = work / "experiment.py"
module.write_text(source)
print("experiment directory:",work,flush=True)
namespace = {}
exec(compile(source,str(module),"exec"),namespace)
namespace["run"](work)
```
