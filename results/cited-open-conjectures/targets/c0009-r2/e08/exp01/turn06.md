```python
import sys, time, tempfile, subprocess
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-b3-", dir=".")).resolve()
p = w/"replay.py"
p.write_text(r'''
import sys, time, gzip, hashlib, shutil
from itertools import combinations
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
mode, case = sys.argv[1:]
n = 27 if mode=="control" else 28
E = {e:i for i,e in enumerate(combinations(range(n),2),1)}
top = len(E)
F, ranks = [], {}
def var():
    global top
    top += 1
    return top
def neg(x):
    return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
def ge(s,i,j,k):
    return True if k<=1 else ranks.get((s,i,j,k),False)
for h in range(1,n):
    for i in range(n-h):
        for s in (0,1):
            for k in range(2,min(8,h+1)+1):
                ranks[s,i,i+h,k] = var()
for (i,j),e in E.items():
    for s in (0,1):
        a,b = (i+1,j) if s==0 else (i,j-1)
        c,d = (i,j-1) if s==0 else (i+1,j)
        for k in range(2,10):
            q,skip,take = ge(s,i,j,k),ge(s,a,b,k),ge(1-s,c,d,k-1)
            # Exact recurrence: q iff skip or (red and take).
            add(neg(skip),q)
            add(e,neg(take),q)
            add(neg(q),skip,-e)
            add(neg(q),skip,take)
            if k>=3: add(neg(q),ge(s,i,j,k-1))
for i,j,k,l in combinations(range(n),4):
    add(-E[i,j],-E[j,k],-E[k,l],-E[i,l])

D = {e:var() for e in E}
for i,j,k in combinations(range(n),3):
    add(-E[i,j],-E[j,k],D[i,k])
    add(-E[i,j],-E[i,k],-D[j,k])
    add(-E[i,k],-E[j,k],-D[i,j])
Q = {}
for (i,j),e in E.items():
    # If there is no vertex on a side, always permit the other side.
    if j==i+1: add(-D[i,j])
    if (i,j)==(0,n-1): add(D[i,j])
    for u,v,sgn in ((i,j,-D[i,j]),(j,i,D[i,j])):
        q = var()
        add(-q,e)
        add(-q,sgn)
        add(-e,-sgn,q)
        Q[u,v] = q

# Scan u's blue neighbors cyclically starting just after u. A blue edge
# among two neighbors in scan order can ONLY go from an out-neighbor to
# a later in-neighbor: every blue triangle is cyclically oriented in
# circular vertex order. Thus an I*O* subsequence is a red clique.
for u in range(n):
    I = [True]+[False]*8
    M = [True]+[False]*8
    for v in [(u+h)%n for h in range(1,n)]:
        inc,out = Q[v,u],Q[u,v]
        J,T = [True],[True]
        for k in range(1,10):
            j = var() if k<=8 else False
            t = var() if k<=8 else False
            if k<=8:
                add(neg(I[k]),j)
                add(neg(M[k]),t)
            add(-inc,neg(I[k-1]),j)
            add(neg(j),t)
            add(-out,neg(M[k-1]),t)
            J.append(j)
            T.append(t)
        I,M = J[:9],T[:9]

if mode=="control":
    rows = [int(x,16) for x in """550007e 27fc 5500078 27f0 27e0
    5500040 5500000 ef00 ee00 fc00 3e800 ff000 2afe000 2c000
    20f8000 f0000 2ae0000 2ac0000 2a80000 2a00000 7e00000
    7c00000 7800000 7000000 6000000 4000000 0""".split()]
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve(assumptions=[-e if rows[i]>>j&1 else e for (i,j),e in E.items()])
    print("K27 control extends to exact ranks and I*O* constraints",flush=True)
    sys.exit()

# Branch 3, mirror branch 3; invariant under global reversal. The
# assignments RB and BR to (1,25),(2,26) are reversals of one another.
for e in (-E[0,27],-E[1,27],E[1,26],-E[0,26]):
    add(e)
for color,e in zip(case,(E[1,25],E[2,26]),strict=True):
    add(e if color=="B" else -e)
raw = W/(case+".drup")
if mode=="solve":
    start = time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat = s.solve()
        print(case,"SAT" if sat else "UNSAT (unchecked)",
              s.accum_stats()["conflicts"],"conflicts",round(time.monotonic()-start,2),"seconds",flush=True)
        if sat:
            pos = {x for x in s.get_model() if x>0}
            mask = sum(1<<(e-1) for e in E.values() if e in pos)
            r = [[0]*n for _ in range(n)]
            for (i,j),e in E.items(): r[i][j] = r[j][i] = int(e not in pos)
            left = right = nine = four = cyc = 0
            for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
                nine += 1
                if r[a][i]:
                    left += r[i][b] and r[b][h] and r[h][c] and r[c][g] and r[g][d] and r[d][f] and r[f][e]
                    right += r[a][h] and r[h][b] and r[b][g] and r[g][c] and r[c][f] and r[f][d] and r[d][e]
            for a,b,c,d in combinations(range(n),4):
                four += 1
                cyc += not (r[a][b] or r[b][c] or r[c][d] or r[a][d])
            print("blue mask",hex(mask),"counts",nine,left,right,four,cyc,flush=True)
            assert (nine,left,right,four,cyc)==(6906900,0,0,20475,0)
            (W/(case+".witness")).write_text(hex(mask)+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
else:
    count = 0
    root = done = False
    h = hashlib.sha256()
    # Respect deletion hints by periodically rebuilding from surviving
    # checked lemmas. The retained addition-only proof needs no deletions.
    live = {}
    s = Minisat22(bootstrap_with=F)
    with raw.open("rb") as pf, gzip.open(W/(case+".rup.gz"),"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                live.pop(tuple(sorted(map(int,line.split()[1:-1]))),None)
                continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not root:
                ok,_ = s.propagate(assumptions=[-x for x in xs])
                assert not ok,(case,"non-RUP",count+1)
            out.write(line)
            h.update(line)
            count += 1
            if not xs:
                done = True
                break
            if not root:
                root = not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))] = xs
                if count%40000==0 and not root:
                    s.delete()
                    s = Minisat22(bootstrap_with=F)
                    for c in live.values():
                        if not s.add_clause(c,no_return=False):
                            root = True
                            break
    s.delete()
    assert done
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),flush=True)
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    raw.unlink()
''')
print("Replay directory:",w,flush=True)
end = time.monotonic()+282
def run(mode,case,budget):
    left = min(budget,end-time.monotonic())
    if left<1: return False
    try:
        subprocess.run([sys.executable,"-u",str(p),mode,case],timeout=left,check=True)
        return True
    except subprocess.TimeoutExpired:
        print(case,mode,"timeout; unresolved",flush=True)
        return False

if run("control","--",12):
    for case,budget in (("RR",55),("RB",65),("BB",75)):
        if end-time.monotonic()<2: break
        if run("solve",case,budget):
            if (w/(case+".witness")).exists(): break
            run("check",case,95)
print("Checked this run:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
