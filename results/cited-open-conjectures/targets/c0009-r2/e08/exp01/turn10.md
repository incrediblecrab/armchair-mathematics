```python
import gzip, hashlib, subprocess, sys, tempfile, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-degree-", dir=".")).resolve()
p = w / "replay.py"
p.write_text(r'''
import gzip, hashlib, shutil, sys, time
from itertools import combinations, pairwise
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
mode, branch = sys.argv[1], int(sys.argv[2])
n = 28
E = {ij:k for k,ij in enumerate(combinations(range(n),2),1)}
F = []
top = len(E)
def edge(a,b):
    return E[min(a,b),max(a,b)]
def neg(x):
    return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])

# In the stratum with maximum blue degree <=15, every blue degree is
# exactly 15: the telescoping rank bound gives >=210 blue edges.
# Equality forces every boundary rank to its upper bound, and every
# red edge to increase the sum of its two incoming ranks by exactly 2.
# Thus on red the two outgoing ranks are the swapped incoming ranks +1.
D = {}
for h in range(1,n):
    for i in range(n-h):
        for s in (0,1):
            for k in range(2,min(8,h+1)+1):
                top += 1
                D[s,i,i+h,k] = top
def ge(s,i,j,k):
    return True if k<=1 else D.get((s,i,j,k),False)
for (i,j),e in E.items():
    for s in (0,1):
        a,b = (i+1,j) if s==0 else (i,j-1)
        c,d = (i,j-1) if s==0 else (i+1,j)
        for k in range(2,10):
            q,skip,take = ge(s,i,j,k),ge(s,a,b,k),ge(1-s,c,d,k-1)
            add(neg(skip),q)
            add(e,neg(take),q)
            add(-e,neg(q),skip)
            add(e,neg(q),take)
            add(neg(q),ge(s,i,j,k-1))
for v in range(n):
    add(ge(0,0,v,min(8,v+1)))
    add(ge(1,v,n-1,min(8,n-v)))
    c = CardEnc.equals([edge(v,j) for j in range(n) if j!=v],15,
                       top_id=top,encoding=EncType.seqcounter)
    F.extend(c.clauses)
    top = c.nv
for a,b,c,d in combinations(range(n),4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

# Two degree-15 vertices have >=2 common blue neighbors if blue-adjacent
# (>=4 if not). All common neighbors lie on a single circular side.
# Consequently a shorter side lacking room for the required number
# contains NO common neighbor.
for (i,j),e in E.items():
    for arc in (range(i+1,j),list(range(j+1,n))+list(range(i))):
        if len(arc)>=4: continue
        for k in arc:
            if len(arc)<2: add(-edge(i,k),-edge(j,k))
            else: add(e,-edge(i,k),-edge(j,k))

path = [edge(i,j) for i,j in pairwise((0,27,1,26,2,25,3,24,4))]
if branch:
    for x in path[:branch-1]: add(-x)
    add(path[branch-1])
name = "regular"+str(branch)
raw = W/(name+".drup")
if mode=="solve":
    start=time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        ans=s.solve()
        print(name,"SAT" if ans else "UNSAT (unchecked)",
              "vars",top,"clauses",len(F),"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-start,2),flush=True)
        if ans:
            pos={x for x in s.get_model() if x>0}
            mask=sum(1<<(e-1) for e in E.values() if e in pos)
            r=[[False]*n for _ in range(n)]
            for (i,j),e in E.items(): r[i][j]=r[j][i]=e not in pos
            lo=hi=cyc=nine=four=0
            for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
                nine+=1
                if r[a][i]:
                    lo+=r[i][b] and r[b][h] and r[h][c] and r[c][g] and r[g][d] and r[d][f] and r[f][e]
                    hi+=r[a][h] and r[h][b] and r[b][g] and r[g][c] and r[c][f] and r[f][d] and r[d][e]
            for a,b,c,d in combinations(range(n),4):
                four+=1
                cyc+=not(r[a][b] or r[b][c] or r[c][d] or r[a][d])
            print("lexicographic blue mask",hex(mask),"blue edges",mask.bit_count(),
                  "nine-subsets,left,right,quadruples,cycles",nine,lo,hi,four,cyc,flush=True)
            assert (nine,lo,hi,four,cyc)==(6906900,0,0,20475,0)
            (W/(name+".witness")).write_text(hex(mask)+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
else:
    h=hashlib.sha256()
    adds=0
    root=done=False
    live={}
    s=Minisat22(bootstrap_with=F)
    tmp=W/(name+".partial.gz")
    with raw.open("rb") as pf, gzip.open(tmp,"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                live.pop(tuple(sorted(map(int,line.split()[1:-1]))),None)
                continue
            xs=list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not root:
                ok,_=s.propagate(assumptions=[-x for x in xs])
                assert not ok,(name,"non-RUP",adds+1,xs)
            adds+=1
            out.write(line)
            h.update(line)
            if not xs: done=True; break
            if not root:
                root=not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))]=xs
                if adds%40000==0 and not root:
                    s.delete()
                    s=Minisat22(bootstrap_with=F)
                    for c in live.values():
                        if not s.add_clause(c,no_return=False): root=True; break
    s.delete()
    assert done
    tmp.replace(W/(name+".rup.gz"))
    (W/(name+".checked")).write_text(f"{adds} {h.hexdigest()}\n")
    print(name,"CHECKED RUP additions",adds,"sha256",h.hexdigest(),flush=True)
    raw.unlink()
''')
print("Replay directory:",w,flush=True)
end=time.monotonic()+282
def run(action,b,budget):
    left=min(budget,end-time.monotonic())
    if left<1: return False
    try:
        subprocess.run([sys.executable,"-u",str(p),action,str(b)],timeout=left,check=True)
        return True
    except subprocess.TimeoutExpired:
        print("regular",b,action,"timeout; unresolved",flush=True)
        return False

# Branch zero denotes the entire regular stratum, with no path units.
for b,budget in ((0,95),(3,45),(2,45),(1,70)):
    if end-time.monotonic()<2: break
    if run("solve",b,budget):
        if (w/f"regular{b}.witness").exists(): break
        if run("check",b,115) and b==0: break
print("Certified:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
