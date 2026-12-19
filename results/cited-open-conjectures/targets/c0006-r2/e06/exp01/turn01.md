```python
from pathlib import Path
import tempfile, sys, shutil, time

work = Path(tempfile.mkdtemp(prefix="mc4-ap8-p-"))
print("Artifact directory:", work, flush=True)
print("External DRAT checker:", shutil.which("drat-trim"), flush=True)

src = r'''
from itertools import combinations
from math import comb
from pathlib import Path
from time import monotonic
import hashlib, shutil, subprocess
from pysat.solvers import Solver

V = range(1, 25)
parent = [int(x, 16) for x in
          "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0".split()] + [0]
assert len(parent) == 24

def adj(rows):
    n = len(rows)
    r = [[0]*(n+1) for _ in range(n+1)]
    for i, mask in enumerate(rows, 1):
        assert 0 <= mask < 1 << (n-i)
        for j in range(i+1, n+1):
            r[i][j] = r[j][i] = (mask >> (j-i-1)) & 1
    return r

def enumerate_direct(rows):
    r = adj(rows)
    vs = range(1, len(rows)+1)
    nr = nb = n4 = n8 = 0
    for a,b,c,d in combinations(vs, 4):
        n4 += 1
        nr += r[a][b] & r[b][c] & r[c][d] & r[d][a]
    for a,b,c,d,e,f,g,h in combinations(vs, 8):
        n8 += 1
        nb += not (r[a][h] | r[h][b] | r[b][g] | r[g][c] |
                   r[c][f] | r[f][d] | r[d][e])
    assert (n4,n8) == (comb(len(rows),4),comb(len(rows),8))
    return n4,nr,n8,nb

def tails_direct(rows):
    r = adj(rows)
    return {a for a,b,c,d,e,f in combinations(range(1,len(rows)+1),6)
            if not (r[a][f] | r[f][b] | r[b][e] | r[e][c] | r[c][d])}

def forced(starts,p):
    return {i for i in V if i<p or (i>p and i in starts)}

def extend(rows,p):
    f = forced(tails_direct(rows),p)
    return [mask | (int(i in f) << (24-i)) for i,mask in enumerate(rows,1)] + [0]

def encoding(p):
    assert 1 <= p <= 25
    clauses = []
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    e = {ij:var() for ij in combinations(V,2)}
    def edge(i,j):
        return e[min(i,j),max(i,j)]

    # Positive x[i,j] means red. An increasing red two-edge path
    # i,b,j is incompatible with a red common neighbour outside [i,j].
    inside = {}
    for i,j in e:
        if j-i < 2:
            continue
        z = inside[i,j] = var()
        for b in range(i+1,j):
            clauses.append([-edge(i,b),-edge(b,j),z])
        for t in (*range(1,i), *range(j+1,25)):
            clauses.append([-edge(i,t),-edge(j,t),-z])
    for a,b,c,d in combinations(V,4):
        clauses.append([-e[a,b],-e[b,c],-e[c,d],-e[a,d]])

    # Even m: minimum exactly i, maximum at most j, start on left.
    # Odd m: maximum exactly j, minimum at least i, start on right.
    D = {}
    for m in range(2,8):
        for i,j in e:
            if j-i < m-1:
                continue
            z = D[m,i,j] = var()
            old = D.get((m,i,j-1) if m%2==0 else (m,i+1,j))
            child = None if m==2 else D[(m-1,i+1,j) if m%2==0 else (m-1,i,j-1)]
            # z <=> old OR (blue(i,j) AND child); child is true at m=2.
            if old is not None:
                clauses.append([-old,z])
            clauses.append([e[i,j],z] + ([] if child is None else [-child]))
            opt = [] if old is None else [old]
            clauses.append([-z,-e[i,j]] + opt)
            if child is not None:
                clauses.append([-z,child] + opt)
            if m>=4:
                clauses.append([-z,D[m-2,i,j]])
    for i,j in e:
        if j-i>=7:
            clauses.append([e[i,j],-D[7,i+1,j]])

    # F-membership: true before p, false at p, otherwise D[6,i,24].
    # Negating (inside AND i in F AND j in F) does not require guessing F.
    def notF(i):
        if i<p:
            return []
        if i==p or (6,i,24) not in D:
            return None
        return [-D[6,i,24]]
    for (i,j),z in inside.items():
        a,b = notF(i),notF(j)
        if a is not None and b is not None:
            clauses.append([-z]+a+b)
    return nv,clauses,e

def dimacs(path,nv,clauses):
    with path.open("w") as f:
        print("p cnf",nv,len(clauses),file=f)
        for c in clauses:
            print(*c,0,file=f)

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def check_proof(cnf,proof,clauses):
    checker = shutil.which("drat-trim")
    if checker:
        proc = subprocess.run([checker,str(cnf),str(proof)],capture_output=True)
        if proc.returncode or b"s VERIFIED" not in proc.stdout:
            raise RuntimeError((proc.returncode,proc.stdout[-500:],proc.stderr[-500:]))
        return "drat-trim VERIFIED"
    # Glucose emits DRUP. Ignore deletions: keeping proved consequences
    # only strengthens unit propagation. Use a distinct solver for BCP only.
    with Solver(name="m22") as chk:
        for c in clauses:
            if not chk.add_clause(c,no_return=False):
                return "input unit conflict"
        adds = 0
        with proof.open() as f:
            for lineno,line in enumerate(f,1):
                s = line.split()
                if not s or s[0]=="d":
                    continue
                assert s[-1]=="0"
                c = list(map(int,s[:-1]))
                ok,_ = chk.propagate(assumptions=[-x for x in c])
                if ok:
                    raise RuntimeError(f"non-RUP addition on proof line {lineno}: {c[:20]}")
                adds += 1
                if not c or not chk.add_clause(c,no_return=False):
                    return f"RUP contradiction after {adds} checked additions"
    raise RuntimeError("no contradiction in proof")

def branch(work,p,budget,seed=True):
    nv,clauses,e = encoding(p)
    start = monotonic()
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as sol:
        if seed:
            r = adj(parent)
            sol.set_phases([v if r[i][j] else -v for (i,j),v in e.items()])
        sol.conf_budget(budget)
        result = sol.solve_limited()
        stats = sol.accum_stats()
        if result is True:
            model = set(sol.get_model())
            rows = [sum(1 << (j-i-1) for j in range(i+1,25) if e[i,j] in model) for i in V]
            rows = extend(rows,p)
            counts = enumerate_direct(rows)
            print("SAT",p,"row masks:",*(f"{x:x}" for x in rows),flush=True)
            print("n4, red MC4, n8, blue AP8:",counts,flush=True)
            assert counts == (12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
        elif result is False:
            cnf,proof = work/f"p{p}.cnf",work/f"p{p}.drup"
            dimacs(cnf,nv,clauses)
            with proof.open("w") as f:
                for line in sol.get_proof():
                    print(line,file=f)
            verified = check_proof(cnf,proof,clauses)
            print("UNSAT",p,verified,"sha256",digest(cnf),digest(proof),flush=True)
            (work/f"p{p}.checked").write_text(verified+"\n")
        print("p",p,"result",result,"conflicts",stats["conflicts"],
              "seconds",round(monotonic()-start,2),flush=True)
        return result
'''
(work/"experiment.py").write_text(src)
sys.path.insert(0,str(work))
import experiment as ex

print("Parent baseline (n4,red,n8,blue):",ex.enumerate_direct(ex.parent),flush=True)
starts = ex.tails_direct(ex.parent)
r = ex.adj(ex.parent)
path_ends = {(a,c) for a,b,c in ex.combinations(ex.V,3) if r[a][b] and r[b][c]}
print("Parent AP6 starts:",sorted(starts),flush=True)
print("Parent's admissible p:",[p for p in range(1,26)
      if not any({a,c} <= ex.forced(starts,p) for a,c in path_ends)],flush=True)

t0 = time.monotonic()
for p in [1,25,*range(24,1,-1)]:
    if time.monotonic()-t0 > 235:
        break
    if ex.branch(work,p,10000) is True:
        break
```
