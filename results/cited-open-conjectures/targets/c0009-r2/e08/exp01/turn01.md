```python
import os, sys, shutil, tempfile, subprocess
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="p9c4-", dir=".")).resolve()
print("Certificate directory:", work, flush=True)
print("Native checkers:", {x: shutil.which(x) for x in ("drat-trim", "gratgen")}, flush=True)

program = r'''
import gzip, hashlib, shutil, sys, time
from itertools import combinations, pairwise
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
P = (0,27,1,26,2,25,3,24,4)

def formula(n):
    edges = {p:k for k,p in enumerate(combinations(range(n),2),1)}
    top = len(edges)
    rank = {}
    F = []
    for width in range(1,n):
        for i in range(n-width):
            j = i+width
            for s in (0,1):
                for t in range(2,min(8,width+1)+1):
                    top += 1
                    rank[s,i,j,t] = top
    def ge(s,i,j,t):
        if t <= 1: return True
        return rank.get((s,i,j,t),False)
    def neg(v):
        return not v if type(v) is bool else -v
    def clause(*xs):
        if not any(x is True for x in xs):
            F.append([x for x in xs if x is not False])
    for (i,j),blue in edges.items():
        for s in (0,1):  # 0 starts at j, 1 starts at i
            si,sj = (i+1,j) if s == 0 else (i,j-1)
            ri,rj = (i,j-1) if s == 0 else (i+1,j)
            for t in range(2,10):
                out = ge(s,i,j,t)
                clause(neg(ge(s,si,sj,t)),out)
                clause(blue,neg(ge(1-s,ri,rj,t-1)),out)
                if t >= 3:
                    clause(neg(out),ge(s,i,j,t-1))
    for i,j,k,l in combinations(range(n),4):
        F.append([-edges[i,j],-edges[j,k],-edges[k,l],-edges[i,l]])
    return edges,top,F

def direct(n,blue):
    r = [[False]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        r[i][j] = r[j][i] = (i,j) not in blue
    left = right = nine = four = cycles = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        nine += 1
        if r[a][i]:
            left += (r[i][b] and r[b][h] and r[h][c] and r[c][g]
                     and r[g][d] and r[d][f] and r[f][e])
            right += (r[a][h] and r[h][b] and r[b][g] and r[g][c]
                      and r[c][f] and r[f][d] and r[d][e])
    for a,b,c,d in combinations(range(n),4):
        four += 1
        cycles += not (r[a][b] or r[b][c] or r[c][d] or r[a][d])
    print("order,blue edges,nine-subsets,left,right,quadruples,cycles:",
          n,len(blue),nine,left,right,four,cycles,flush=True)
    return left,right,cycles

def instance(b):
    E,top,F = formula(28)
    path = [E[tuple(sorted(e))] for e in pairwise(P)]
    F += [[-x] for x in path[:b-1]] + [[path[b-1]]]
    return E,top,F

def run(b):
    E,top,F = instance(b)
    t = time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        result = s.solve()
        print("branch",b,"SAT" if result else "UNSAT (unchecked)",
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-t,2),flush=True)
        if result:
            pos = {x for x in s.get_model() if x>0}
            blue = {e for e,x in E.items() if x in pos}
            mask = hex(sum(1<<(E[e]-1) for e in blue))
            print("lexicographic blue mask:",mask,flush=True)
            assert direct(28,blue) == (0,0,0)
            (W/f"b{b}.witness").write_text(mask+"\n")
        else:
            s.prfile.seek(0)
            temp = W/f"b{b}.partial"
            with temp.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
            temp.replace(W/f"b{b}.drup")

def check(b):
    _,_,F = instance(b)
    src = W/f"b{b}.drup"
    dst = W/f"b{b}.rup.gz"
    count = 0
    done = False
    digest = hashlib.sha256()
    # Ignore deletion steps. This only strengthens the propagation database.
    with Minisat22(bootstrap_with=F) as v, src.open("rb") as pf, gzip.open(dst,"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "): continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            ok,_ = v.propagate(assumptions=[-x for x in xs])
            if ok and v.get_status() is not False:
                raise ValueError(f"non-RUP addition {count+1}: {xs}")
            count += 1
            out.write(line)
            digest.update(line)
            if not xs:
                done = True
                break
            v.add_clause(xs)
    assert done, "missing checked empty clause"
    (W/f"b{b}.checked").write_text(f"{count} {digest.hexdigest()}\n")
    src.unlink()
    print("branch",b,"CHECKED RUP additions",count,"sha256",digest.hexdigest(),flush=True)

if __name__ == "__main__":
    action = sys.argv[1]
    if action == "control":
        rows = [int(x,16) for x in """550007e 27fc 5500078 27f0 27e0 5500040 5500000
        ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000
        2a80000 2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0""".split()]
        E,_,F = formula(27)
        blue = {(i,j) for i,j in E if not (rows[i]>>j)&1}
        assert direct(27,blue)==(0,0,0)
        with Minisat22(bootstrap_with=F) as s:
            assert s.solve(assumptions=[x if e in blue else -x for e,x in E.items()])
        E,top,F = formula(28)
        print("K28 edge vars,rank vars,base clauses:",len(E),top-len(E),len(F),flush=True)
    elif action == "run":
        run(int(sys.argv[2]))
    elif action == "check":
        check(int(sys.argv[2]))
'''
script = work/"experiment.py"
script.write_text(program)
def invoke(*args, limit):
    try:
        subprocess.run([sys.executable,"-u",str(script),*map(str,args)],
                       timeout=limit, check=True)
    except subprocess.TimeoutExpired:
        print(*args,"time slice exhausted (no conclusion)",flush=True)

invoke("control",limit=18)
import time
deadline = time.monotonic()+261
for b in range(8,0,-1):
    budget = min(45, max(1,(deadline-time.monotonic())/b))
    invoke("run",b,limit=budget)
    if (work/f"b{b}.witness").exists(): break
    if (work/f"b{b}.drup").exists() and time.monotonic()<deadline-2:
        invoke("check",b,limit=min(15,deadline-time.monotonic()-1))
print("Retained:",sorted(p.name for p in work.iterdir()),flush=True)
```
