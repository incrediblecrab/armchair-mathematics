```python
import sys, subprocess, tempfile, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-", dir=".")).resolve()
script = w / "replay.py"
script.write_text(r'''
import gzip, hashlib, shutil, sys, time
from itertools import combinations
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
case, action = sys.argv[1:]
E = {p:k for k,p in enumerate(combinations(range(28),2),1)}
D, F, top = {}, [], len(E)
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

units = {
    "b4m2": [-E[0,27],-E[1,27],-E[1,26],E[2,26],E[0,26]],
    "b3m3": [-E[0,27],-E[1,27],E[1,26],-E[0,26]],
    "b3m2": [-E[0,27],-E[1,27],E[1,26],E[0,26]],
}[case]
F.extend([x] for x in units)
raw = W/(case+".drup")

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
    print("nine-subsets,left,right,quadruples,cycles",n9,lo,hi,n4,cyc,flush=True)
    assert (n9,lo,hi,n4,cyc)==(6906900,0,0,20475,0)

if action=="solve":
    start = time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        ans = s.solve()
        print(case,"SAT" if ans else "UNSAT (unchecked)",
              s.accum_stats()["conflicts"],"conflicts;",
              round(time.monotonic()-start,2),"seconds",flush=True)
        if ans:
            pos = {x for x in s.get_model() if x>0}
            mask = hex(sum(1<<(x-1) for x in E.values() if x in pos))
            print("lexicographic blue mask:",mask,flush=True)
            direct(pos)
            (W/(case+".witness")).write_text(mask+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
else:
    # Periodically drop deleted lemmas from the checker. Every clause in
    # a rebuilt database is either original or independently checked.
    start = time.monotonic()
    count = 0
    live = {}
    empty = root_conflict = False
    h = hashlib.sha256()
    s = Minisat22(bootstrap_with=F)
    tmp = W/(case+".partial.gz")
    with raw.open("rb") as pf, gzip.open(tmp,"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                key = tuple(sorted(map(int,line.split()[1:-1])))
                live.pop(key,None)
                continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not root_conflict:
                ok,_ = s.propagate(assumptions=[-x for x in xs])
                if ok:
                    raise RuntimeError(("not RUP",case,count+1,xs))
            out.write(line)
            h.update(line)
            count += 1
            if not xs:
                empty = True
                break
            if not root_conflict:
                root_conflict = not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))] = xs
                if count%25000==0 and not root_conflict:
                    s.delete()
                    s = Minisat22(bootstrap_with=F)
                    for c in live.values():
                        if not s.add_clause(c,no_return=False):
                            root_conflict = True
                            break
    s.delete()
    assert empty
    tmp.replace(W/(case+".rup.gz"))
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),
          "check seconds",round(time.monotonic()-start,2),flush=True)
    raw.unlink()
''')
print("Replay and certificate directory:",w,flush=True)
end = time.monotonic()+284

def invoke(case,action,budget):
    left = min(budget,end-time.monotonic())
    if left < 1:
        return
    try:
        subprocess.run([sys.executable,"-u",str(script),case,action],
                       timeout=left,check=True)
    except subprocess.TimeoutExpired:
        print(case,action,"time slice exhausted; not certified",flush=True)

for case,solve_budget in (("b4m2",65),("b3m3",100),("b3m2",100)):
    if end-time.monotonic()<2: break
    invoke(case,"solve",solve_budget)
    if (w/(case+".witness")).exists(): break
    if (w/(case+".drup")).exists():
        invoke(case,"check",end-time.monotonic())
print("Checked this run:",[p.stem for p in sorted(w.glob("*.checked"))],flush=True)
```
