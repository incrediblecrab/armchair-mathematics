```python
import sys, subprocess, tempfile, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-maxblue-", dir=".")).resolve()
p = w / "replay.py"
p.write_text(r'''
import gzip, hashlib, shutil, sys, time
from itertools import combinations
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22
W = Path(__file__).resolve().parent
mode,case = sys.argv[1:]
n = 27 if mode=="control" else 28
E = {e:i for i,e in enumerate(combinations(range(n),2),1)}
def edge(i,j): return E[min(i,j),max(i,j)]
F=[]
top=len(E)
def var():
    global top
    top+=1
    return top
def neg(x):
    return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
rank={}
def ge(s,i,j,k):
    return True if k<=1 else rank.get((s,i,j,k),False)
for h in range(1,n):
    for i in range(n-h):
        for s in (0,1):
            for k in range(2,min(8,h+1)+1):
                rank[s,i,i+h,k]=var()
for (i,j),e in E.items():
    for s in (0,1):
        a,b=(i+1,j) if s==0 else (i,j-1)
        c,d=(i,j-1) if s==0 else (i+1,j)
        for k in range(2,10):
            q=ge(s,i,j,k)
            add(neg(ge(s,a,b,k)),q)
            add(e,neg(ge(1-s,c,d,k-1)),q)
            if k>=3: add(neg(q),ge(s,i,j,k-1))
for i,j,k,l in combinations(range(n),4):
    add(-E[i,j],-E[j,k],-E[k,l],-E[i,l])

units=[]
if mode!="control":
    units=[-E[0,27],-E[1,27],E[1,26]]
    if case=="m2": units.append(E[0,26])
    else:
        units += [-E[0,26],E[1,25],E[2,26]]
        if case in ("BBR","BBB"): units.append(E[2,25] if case=="BBB" else -E[2,25])
    for x in units: add(x)

# Work with a maximal blue graph subject to the branch units. Adding a
# blue edge only deletes red paths. A nonfixed red ij must therefore
# have a blue three-edge path from i to j in one of the two circular
# arcs, since exactly such a path becomes a perimeter upon adding ij.
def arc(i,j):
    return [(i+d)%n for d in range(1,(j-i)%n)]
P={}
for i in range(n):
    for j in range(n):
        if i==j: continue
        terms=[]
        for k in arc(i,j):
            x,y=edge(i,k),edge(k,j)
            t=var()
            add(-x,-y,t)
            add(-t,x)
            add(-t,y)
            terms.append(t)
        if len(terms)>1:
            q=var()
            for t in terms: add(-t,q)
            add(-q,*terms)
        else:
            q=terms[0] if terms else False
        P[i,j]=q
fixedred={-x for x in units if x<0}
for (i,j),e in E.items():
    add(neg(P[i,j]),neg(P[j,i]))
    support=[]
    for a,b in ((i,j),(j,i)):
        for k in arc(a,b):
            q=P[a,k]
            if q is False: continue
            x=edge(k,b)
            add(neg(q),-x,-e)
            if e not in fixedred:
                t=var()
                add(-t,q)
                add(-t,x)
                support.append(t)
    if e not in fixedred: add(e,*support)

if mode=="control":
    rows=[int(x,16) for x in """550007e 27fc 5500078 27f0 27e0
    5500040 5500000 ef00 ee00 fc00 3e800 ff000 2afe000 2c000
    20f8000 f0000 2ae0000 2ac0000 2a80000 2a00000 7e00000
    7c00000 7800000 7000000 6000000 4000000 0""".split()]
    B={e for e,(i,j) in enumerate(E,1) if not (rows[i]>>j)&1}
    per={e:[] for e in E.values()}
    for a,b,c,d in combinations(range(n),4):
        q={E[a,b],E[b,c],E[c,d],E[a,d]}
        for e in q: per[e].append(q-{e})
    before=len(B)
    for e in E.values():
        if e not in B and not any(q<=B for q in per[e]): B.add(e)
    assert all(any(q<=B for q in per[e]) for e in E.values() if e not in B)
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve(assumptions=[e if e in B else -e for e in E.values()])
    print("K27 blue edges before/after exact saturation:",before,len(B),flush=True)
    sys.exit()

raw=W/(case+".drup")
if mode=="solve":
    start=time.monotonic()
    print(case,"variables",top,"clauses",len(F),flush=True)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat=s.solve()
        print(case,"SAT" if sat else "UNSAT (unchecked)",
              s.accum_stats()["conflicts"],"conflicts",round(time.monotonic()-start,2),"seconds",flush=True)
        if sat:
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
            print("lexicographic blue mask",hex(mask),"counts",nine,lo,hi,four,cyc,flush=True)
            assert (nine,lo,hi,four,cyc)==(6906900,0,0,20475,0)
            (W/(case+".witness")).write_text(hex(mask)+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
else:
    h=hashlib.sha256()
    count=0
    root=done=False
    live={}
    s=Minisat22(bootstrap_with=F)
    with raw.open("rb") as pf, gzip.open(W/(case+".rup.gz"),"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "):
                live.pop(tuple(sorted(map(int,line.split()[1:-1]))),None)
                continue
            xs=list(map(int,line.split()))
            assert xs and xs.pop()==0
            if not root:
                ok,_=s.propagate(assumptions=[-x for x in xs])
                assert not ok,(case,"non-RUP",count+1)
            count+=1
            out.write(line)
            h.update(line)
            if not xs: done=True; break
            if not root:
                root=not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))]=xs
                if count%40000==0 and not root:
                    s.delete()
                    s=Minisat22(bootstrap_with=F)
                    for c in live.values():
                        if not s.add_clause(c,no_return=False): root=True; break
    s.delete()
    assert done
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),flush=True)
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    raw.unlink()
''')
print("Replay directory:",w,flush=True)
end=time.monotonic()+284
def run(action,case,budget):
    left=min(budget,end-time.monotonic())
    if left<1: return False
    try:
        subprocess.run([sys.executable,"-u",str(p),action,case],timeout=left,check=True)
        return True
    except subprocess.TimeoutExpired:
        print(case,action,"timeout; unresolved",flush=True)
        return False

if run("control","-",12):
    for case,budget in (("BBR",95),("BBB",95),("m2",75)):
        if end-time.monotonic()<2: break
        if run("solve",case,budget):
            if (w/(case+".witness")).exists(): break
            run("check",case,115)
print("Checked this run:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
