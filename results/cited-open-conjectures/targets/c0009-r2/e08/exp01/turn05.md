```python
import sys, tempfile, subprocess, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-ranks-", dir=".")).resolve()
p = w/"replay.py"
p.write_text(r'''
import sys, time, gzip, hashlib, shutil
from itertools import combinations, pairwise
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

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
def clause(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
def rank(s,i,j,t):
    return True if t<=1 else ranks.get((s,i,j,t),False)

for width in range(1,n):
    for i in range(n-width):
        j = i+width
        for s in (0,1):
            for t in range(2,min(8,width+1)+1):
                ranks[s,i,j,t] = var()
for (i,j),e in E.items():
    for s in (0,1):
        a,b = (i+1,j) if s==0 else (i,j-1)
        c,d = (i,j-1) if s==0 else (i+1,j)
        for t in range(2,10):
            q = rank(s,i,j,t)
            clause(neg(rank(s,a,b,t)),q)
            clause(e,neg(rank(1-s,c,d,t-1)),q)
            if t>=3: clause(neg(q),rank(s,i,j,t-1))
for i,j,k,l in combinations(range(n),4):
    clause(-E[i,j],-E[j,k],-E[k,l],-E[i,l])

# A pair cannot have common blue neighbors both inside and outside:
# those four vertices would have a blue perimeter.
D = {e:var() for e in E}
for i,j,k in combinations(range(n),3):
    clause(-E[i,j],-E[j,k],D[i,k])
    clause(-E[i,j],-E[i,k],-D[j,k])
    clause(-E[i,k],-E[j,k],-D[i,j])

# Orient each blue pair. Every blue triangle i<j<k is i->j->k->i.
# Consequently the in-neighbors and out-neighbors of u are red cliques.
Q = {}
for (i,j),e in E.items():
    for u,v,sgn in ((i,j,-D[i,j]),(j,i,D[i,j])):
        q = var()
        clause(-q,e)
        clause(-q,sgn)
        clause(-e,-sgn,q)
        Q[u,0,v] = Q[v,1,u] = q

# Independently count the members of each such clique in nested intervals.
# A member at either extreme starts a red traversal through the entire
# clique in that interval, so its corresponding rank is at least the count.
order = [i//2 if i%2==0 else n-1-i//2 for i in range(n)][::-1]
deficits = []
for u in range(n):
    for side in (0,1):
        prev = [True]+[False]*8
        lo,hi = n,-1
        for v in order:
            lo,hi = min(lo,v),max(hi,v)
            bit = Q.get((u,side,v),False)
            if bit is not False:
                curr = [True]
                for k in range(1,9):
                    if prev[k-1] is False:
                        curr.append(False)
                        continue
                    q = var()
                    curr.append(q)
                    # q <=> prev[k] or (bit and prev[k-1])
                    clause(neg(prev[k]),q)
                    clause(-bit,neg(prev[k-1]),q)
                    clause(-q,prev[k],bit)
                    clause(-q,prev[k],prev[k-1])
                clause(-bit,neg(prev[8]))
                prev = curr
            for s,endpt in ((0,hi),(1,lo)):
                member = Q.get((u,side,endpt),False)
                for k in range(2,9):
                    clause(neg(member),neg(prev[k]),rank(s,lo,hi,k))
        deficits.extend(neg(x) for x in prev[1:])

# Each red ij contributes at least 2 to the sum of its two skip-rank
# differences. Telescoping gives |red| <= sum_j min(j,7).
# Hence sum(8 - clique_size) = 16n-2|blue| is bounded as follows.
budget = 16*n-2*(len(E)-sum(min(j,7) for j in range(n)))
assert all(type(x) is int for x in deficits)
counter = CardEnc.atmost(deficits,budget,top_id=top,encoding=EncType.cardnetwrk)
top = counter.nv
F.extend(counter.clauses)

if mode=="control":
    rows = list(map(lambda x:int(x,16),"""550007e 27fc 5500078 27f0 27e0
    5500040 5500000 ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000
    f0000 2ae0000 2ac0000 2a80000 2a00000 7e00000 7c00000 7800000
    7000000 6000000 4000000 0""".split()))
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve(assumptions=[-e if rows[i]>>j&1 else e for (i,j),e in E.items()])
    print("K27 fixed witness extends to strengthened ranks and counts",flush=True)
    sys.exit()

path = (0,27,1,26,2,25,3,24,4)
b = int(case[1])
pe = [E[tuple(sorted(e))] for e in pairwise(path)]
F.extend([[-e] for e in pe[:b-1]]+[[pe[b-1]]])
if case.endswith("m2"): F.append([E[0,26]])
if case.endswith("m3"): F.append([-E[0,26]])
raw = W/(case+".drup")

if mode=="solve":
    t = time.monotonic()
    print(case,"variables",top,"clauses",len(F),"deficit budget",budget,flush=True)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat = s.solve()
        print(case,"SAT" if sat else "UNSAT (unchecked)",
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-t,2),flush=True)
        if sat:
            pos = {x for x in s.get_model() if x>0}
            mask = sum(1<<(x-1) for x in E.values() if x in pos)
            print("lexicographic blue mask:",hex(mask),flush=True)
            red = [[False]*n for _ in range(n)]
            for (i,j),x in E.items():
                red[i][j] = red[j][i] = x not in pos
            cnt = [0,0,0]
            nine = four = 0
            for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
                nine += 1
                if red[a][i]:
                    cnt[0] += red[i][b] and red[b][h] and red[h][c] and red[c][g] and red[g][d] and red[d][f] and red[f][e]
                    cnt[1] += red[a][h] and red[h][b] and red[b][g] and red[g][c] and red[c][f] and red[f][d] and red[d][e]
            for a,b,c,d in combinations(range(n),4):
                four += 1
                cnt[2] += not (red[a][b] or red[b][c] or red[c][d] or red[a][d])
            print("nine-subsets,quadruples,red-left,red-right,blue:",nine,four,*cnt,flush=True)
            assert (nine,four,*cnt)==(6906900,20475,0,0,0)
            (W/(case+".witness")).write_text(hex(mask)+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
else:
    count = 0
    h = hashlib.sha256()
    empty = conflict = False
    with Minisat22(bootstrap_with=F) as s, raw.open("rb") as pf, gzip.open(W/(case+".rup.gz"),"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "): continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not conflict:
                ok,_ = s.propagate(assumptions=[-x for x in xs])
                assert not ok, (case,"non-RUP",count+1)
            count += 1
            h.update(line)
            out.write(line)
            if not xs:
                empty = True
                break
            if not conflict: conflict = not s.add_clause(xs,no_return=False)
    assert empty
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),flush=True)
''')
end = time.monotonic()+282
def run(action,case,budget):
    left = min(budget,end-time.monotonic())
    if left<1: return False
    try:
        subprocess.run([sys.executable,"-u",str(p),action,case],timeout=left,check=True)
        return True
    except subprocess.TimeoutExpired:
        print(case,action,"timeout; unresolved",flush=True)
        return False

print("Replay directory:",w,flush=True)
if run("control","control",15):
    for case,sec in (("b4m2",65),("b3m3",65),("b1",75),("b2",55)):
        if end-time.monotonic()<2: break
        if run("solve",case,sec):
            if (w/(case+".witness")).exists(): break
            run("check",case,100)
print("Checked:",[q.stem for q in sorted(w.glob("*.checked"))],flush=True)
```
