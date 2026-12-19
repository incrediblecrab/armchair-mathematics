```python
import sys, time, subprocess, tempfile, shutil
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-b4-", dir=".")).resolve()
script = w/"replay.py"
script.write_text(r'''
import gzip, hashlib, shutil, sys, time
from itertools import combinations
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
E = {p:k for k,p in enumerate(combinations(range(28),2),1)}
F = []
D = {}
top = 378
for width in range(1,28):
    for i in range(28-width):
        j = i+width
        for s in (0,1):
            for t in range(2,min(8,width+1)+1):
                top += 1
                D[s,i,j,t] = top

def ge(s,i,j,t):
    return True if t==1 else D.get((s,i,j,t),False)
def neg(x):
    return not x if type(x) is bool else -x
def clause(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
for (i,j),e in E.items():
    for s in (0,1):
        a,b = (i+1,j) if s==0 else (i,j-1)
        c,d = (i,j-1) if s==0 else (i+1,j)
        for t in range(2,10):
            q = ge(s,i,j,t)
            clause(neg(ge(s,a,b,t)),q)
            clause(e,neg(ge(1-s,c,d,t-1)),q)
            if t>=3:
                clause(neg(q),ge(s,i,j,t-1))
for i,j,k,l in combinations(range(28),4):
    F.append([-E[i,j],-E[j,k],-E[k,l],-E[i,l]])
assert len(F)==32487 and top==4606

case = sys.argv[1]
F.extend([[-E[0,27]],[-E[1,27]],[-E[1,26]],[E[2,26]]])
# In branch 4, mirror edges 1 and 3 are already red. Partition by
# mirror edge 2, then (only if red) mirror edge 4. No reversal pruning.
for p,blue in {
    "m2": [((0,26),True)],
    "m4": [((0,26),False),((1,25),True)],
    "m5plus": [((0,26),False),((1,25),False)],
}[case]:
    F.append([E[p] if blue else -E[p]])

def direct(pos):
    r = [[False]*28 for _ in range(28)]
    for (i,j),x in E.items():
        r[i][j] = r[j][i] = x not in pos
    n9 = lo = hi = n4 = cyc = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(28),9):
        n9 += 1
        if r[a][i]:
            lo += (r[i][b] and r[b][h] and r[h][c] and r[c][g]
                   and r[g][d] and r[d][f] and r[f][e])
            hi += (r[a][h] and r[h][b] and r[b][g] and r[g][c]
                   and r[c][f] and r[f][d] and r[d][e])
    for a,b,c,d in combinations(range(28),4):
        n4 += 1
        cyc += not (r[a][b] or r[b][c] or r[c][d] or r[a][d])
    print("subset and embedding counts:",n9,lo,hi,n4,cyc,flush=True)
    assert (n9,lo,hi,n4,cyc)==(6906900,0,0,20475,0)

src = W/(case+".drup")
if sys.argv[2]=="solve":
    start = time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        ans = s.solve()
        print(case,"SAT" if ans else "UNSAT (not yet checked)",
              "conflicts",s.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-start,2),flush=True)
        if ans:
            pos = {x for x in s.get_model() if x>0}
            mask = hex(sum(1<<(x-1) for x in E.values() if x in pos))
            print("lexicographic blue mask:",mask,flush=True)
            direct(pos)
            (W/(case+".witness")).write_text(mask+"\n")
        else:
            s.prfile.seek(0)
            with src.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
else:
    count = 0
    empty = False
    h = hashlib.sha256()
    start = time.monotonic()
    with Minisat22(bootstrap_with=F) as s, src.open("rb") as pf, gzip.open(W/(case+".rup.gz"),"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            ok,_ = s.propagate(assumptions=[-x for x in xs])
            if ok and s.get_status() is not False:
                raise RuntimeError(("not RUP",case,count+1,xs))
            out.write(line)
            h.update(line)
            count += 1
            if not xs:
                empty = True
                break
            s.add_clause(xs)
    assert empty
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    src.unlink()
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),
          "check seconds",round(time.monotonic()-start,2),flush=True)
''')
print("Self-contained replay and certificate directory:",w,flush=True)
end = time.monotonic()+282
def run(case,action,budget):
    left = min(budget,end-time.monotonic())
    if left<1: return
    try:
        subprocess.run([sys.executable,"-u",str(script),case,action],
                       timeout=left,check=True)
    except subprocess.TimeoutExpired:
        print(case,action,"time slice exhausted; not certified",flush=True)

for case,budget in (("m5plus",40),("m4",70),("m2",155)):
    run(case,"solve",budget)
    if (w/(case+".witness")).is_file(): break
    if (w/(case+".drup")).is_file():
        run(case,"check",min(65,end-time.monotonic()))
print("Certified branch-4 subcases:",[p.stem for p in sorted(w.glob("*.checked"))],flush=True)
```
