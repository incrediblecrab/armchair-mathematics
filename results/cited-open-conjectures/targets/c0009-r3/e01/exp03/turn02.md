```python
from itertools import combinations
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import random, shutil, subprocess
from pysat.solvers import Solver

out = Path(mkdtemp(prefix="r94-ranks-"))
rng = random.Random(94027)
start = monotonic()
seed26 = [int(x, 16) for x in
          "0 1 3 7 f 1f 3f 59 9a 189 389 789 f89 908 3f80 7f80 e900 1e100 3e900 72000 fe500 80076 2c1076 7f2000 f90076 1ffe000".split()]

def verify(rows):
    n = len(rows)
    def r(i,j):
        return (rows[j] >> i) & 1
    cycles = sum(not(r(a,b) or r(b,c) or r(c,d) or r(a,d))
                 for a,b,c,d in combinations(range(n),4))
    # Count embeddings by their first two vertices, not by SAT prefix ranks.
    L, H = {}, {}
    for gap in range(1,n):
        for i in range(n-gap):
            j = i+gap
            L[i,j], H[i,j] = [0]*10, [0]*10
            if r(i,j):
                L[i,j][2] = H[i,j][2] = 1
                for m in range(3,10):
                    L[i,j][m] = sum(H[k,j][m-1] for k in range(i+1,j))
                    H[i,j][m] = sum(L[i,k][m-1] for k in range(i+1,j))
    counts = sum(v[9] for v in L.values()), sum(v[9] for v in H.values()), cycles
    print("verified K", n, "(low-first, high-first, blue perimeters)", counts, flush=True)
    assert counts == (0,0,0)

def encode(n):
    edges = list(combinations(range(n),2))
    E = {e:i for i,e in enumerate(edges,1)}
    clauses = [[E[a,b],E[b,c],E[c,d],E[a,d]] for a,b,c,d in combinations(range(n),4)]
    v = len(E)
    T = {}
    # T[i,j,0,t]: some red path of >=t vertices starts at i within [i,j].
    # Side 1 starts at j. t=1 is implicit. Use prefix maxima so extension
    # only needs one predecessor interval, regardless of the next red edge.
    for d in range(1,n):
        for i in range(n-d):
            j = i+d
            for side in (0,1):
                inside = (i+1,j,1) if side==0 else (i,j-1,0)
                inherit = (i,j-1,0) if side==0 else (i+1,j,1)
                for t in range(2,min(8,d+1)+1):
                    v += 1
                    T[i,j,side,t] = v
                    if t>2:
                        clauses.append([-v,T[i,j,side,t-1]])
                    if t<=d:
                        clauses.append([-T[inherit+(t,)],v])
                    c = [-E[i,j],v]
                    if t>2:
                        c.append(-T[inside+(t-1,)])
                    clauses.append(c)
                if d>=8:
                    clauses.append([-E[i,j], -T[inside+(8,)]])
    print("K",n,"prefix CNF:",v,"variables,",len(clauses),"clauses",flush=True)
    return edges,E,T,v,clauses

def run(seed, deadline):
    n = len(seed)+1
    edges,E,T,v,cnf = encode(n)
    def extract(s):
        pos = set(s.get_model())
        rows = [sum(1<<i for i in range(j) if E[i,j] in pos) for j in range(n)]
        verify(rows)
        print("ROW MASKS:", " ".join(format(x,"x") for x in rows),flush=True)
        return rows
    def lifted(q,clone):
        f = [u if u<q else u-1 for u in range(n)]
        f[q] = clone
        def value(i,j):
            a,b = sorted((f[i],f[j]))
            return a==b or (seed[b]>>a)&1
        return {(i,j):value(i,j) for i,j in edges}
    def phases(val):
        p = [E[e] if val[e] else -E[e] for e in edges]
        A, B = {}, {}
        for i in range(n):
            A[i,i] = B[i,i] = 1
        for d in range(1,n):
            for i in range(n-d):
                j=i+d
                A[i,j]=max(A[i,j-1],1+B[i+1,j] if val[i,j] else 1)
                B[i,j]=max(B[i+1,j],1+A[i,j-1] if val[i,j] else 1)
                for t in range(2,min(8,d+1)+1):
                    for z,h in ((0,A[i,j]),(1,B[i,j])):
                        u=T[i,j,z,t]
                        p.append(u if h>=t else -u)
        return p
    # First test insertion at every position with the entire old coloring
    # fixed. Then relax assignments from UNSAT cores; no restricted UNSAT
    # answer is used as an upper bound.
    t0=monotonic()
    stop_local = t0 + .48*(deadline-t0)
    ins = list(range(n))
    rng.shuffle(ins)
    attempts = exact_failed = 0
    with Solver(name="g4",bootstrap_with=cnf) as s:
        for epoch in range(10000):
            if monotonic()>=stop_local:
                break
            for q in ins:
                if monotonic()>=stop_local:
                    break
                val=lifted(q,max(0,min(n-2,q-rng.randrange(2))))
                p=phases(val)
                s.set_phases(p)
                keep = [p[h] for h,e in enumerate(edges) if q not in e]
                if epoch:
                    keep = [x for x in keep if rng.random()>.055*(1+epoch%6)]
                for step in range(1 if epoch==0 else 21):
                    rng.shuffle(keep)
                    s.conf_budget(3000 if epoch==0 else 5500)
                    ans=s.solve_limited(assumptions=keep)
                    attempts+=1
                    if ans is True:
                        print("SAT insertion",q,"epoch",epoch,"free old edges",
                              (n-1)*(n-2)//2-len(keep),flush=True)
                        return extract(s)
                    if ans is None:
                        break
                    if epoch==0:
                        exact_failed+=1
                    core=s.get_core()
                    if not core:
                        break
                    drop=set(rng.sample(core,min(len(core),max(2,len(core)//6))))
                    keep=[x for x in keep if x not in drop]
                    if monotonic()>=stop_local:
                        break
        print("fixed insertions proved impossible",exact_failed,"of",n,
              "local calls",attempts,"stats",s.accum_stats(),flush=True)
    # Fresh unrestricted, proof-logging run. Conflict budgets give progress
    # checkpoints without relying on thread interrupts in the solver backend.
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        s.set_phases(phases(lifted(n//2,n//2)))
        while monotonic()<deadline:
            s.conf_budget(18000)
            ans=s.solve_limited()
            if ans is True:
                print("unrestricted SAT",flush=True)
                return extract(s)
            if ans is False:
                f,p=out/f"{n}.cnf",out/f"{n}.drat"
                with f.open("w") as w:
                    print("p cnf",v,len(cnf),file=w)
                    for c in cnf:
                        print(*c,0,file=w)
                with p.open("w") as w:
                    for line in s.get_proof():
                        print(line,file=w)
                print("unrestricted UNSAT; proof files",f,p,flush=True)
                ck=shutil.which("drat-trim")
                if ck:
                    try:
                        z=subprocess.run([ck,str(f),str(p)],capture_output=True,
                                         timeout=max(1,288-(monotonic()-start)))
                        print("checker",z.returncode,z.stdout[-600:],flush=True)
                    except subprocess.TimeoutExpired:
                        print("proof check timed out",flush=True)
                return None
        print("unrestricted UNKNOWN",s.accum_stats(),flush=True)

verify(seed26)
rows=run(seed26,start+267)
if rows is not None and monotonic()<start+279:
    run(rows,start+284)
```
