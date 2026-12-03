```python
import sys, time, tempfile, subprocess
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-saturated-", dir=".")).resolve()
p = w / "replay.py"
p.write_text(r'''
import gzip, hashlib, sys, time, shutil
from itertools import combinations, pairwise
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22
W = Path(__file__).resolve().parent
mode, case = sys.argv[1:]
n = 27 if mode=="control" else 28
E = {e:i for i,e in enumerate(combinations(range(n),2),1)}
F = []
top = len(E)
def var():
    global top
    top += 1
    return top
def neg(x):
    return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
def step(q,skip,e,take):
    # q iff skip or (not e and take)
    add(neg(skip),q)
    add(e,neg(take),q)
    add(neg(q),skip,-e)
    add(neg(q),skip,take)

# I counts suffix vertices including the current vertex. A counts prefix
# edges before reaching the same state, possibly starting at any vertex.
I,A = {},{}
def inner(s,i,j,k):
    return True if k<=1 else I.get((s,i,j,k),False)
def outer(s,i,j,k):
    return True if k<=0 else A.get((s,i,j,k),False)
for h in range(n):
    for i in range(n-h):
        j=i+h
        for s in (0,1):
            for k in range(2,min(8,h+1)+1):
                I[s,i,j,k]=var()
            if (i>0 if s==0 else j<n-1):
                for k in range(1,min(7,n-1-h)+1):
                    A[s,i,j,k]=var()
for h in range(n):
    for i in range(n-h):
        j=i+h
        for s in (0,1):
            if i<j:
                a,b=(i+1,j) if s==0 else (i,j-1)
                c,d=(i,j-1) if s==0 else (i+1,j)
                for k in range(2,10):
                    q=inner(s,i,j,k)
                    step(q,inner(s,a,b,k),E[i,j],inner(1-s,c,d,k-1))
                    add(neg(q),inner(s,i,j,k-1))
            a,b=(i-1,j) if s==0 else (i,j+1)
            if 0<=a and b<n:
                for k in range(1,9):
                    q=outer(s,i,j,k)
                    step(q,outer(s,a,b,k),E[a,b],outer(1-s,a,b,k-1))
                    add(neg(q),outer(s,i,j,k-1))
            for k in range(1,8):
                add(neg(outer(s,i,j,k)),neg(inner(s,i,j,9-k)))
for a,b,c,d in combinations(range(n),4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
D={e:var() for e in E}
for a,b,c in combinations(range(n),3):
    add(-E[a,b],-E[b,c],D[a,c])
    add(-E[a,b],-E[a,c],-D[b,c])
    add(-E[a,c],-E[b,c],-D[a,b])

units=[]
if mode!="control":
    units=[-E[0,27],-E[1,27],E[1,26]]
    if case=="BB":
        units.extend([-E[0,26],E[1,25],E[2,26]])
    elif case=="m2":
        units.append(E[0,26])
    elif case=="b1":
        units=[E[0,27]]
    else:
        raise ValueError(case)
    for x in units: add(x)

# Without changing any fixed edge, turn blue edges red until no further
# change preserves avoidance. This cannot create a blue perimeter. Each
# nonfixed blue ij must now create a red nine-path if turned red. Such a
# path uses ij in one direction, with an outer prefix and inner suffix.
fixedblue={x for x in units if x>0}
for (i,j),e in E.items():
    if e in fixedblue: continue
    choose=var()
    for s,guard in ((0,choose),(1,-choose)):
        a,b=(i,j-1) if s==0 else (i+1,j)
        for k in range(8):
            add(-e,guard,outer(s,i,j,k+1),inner(1-s,a,b,8-k))

def maxred(red):
    L,R={},{}
    for v in range(n): L[v,v]=R[v,v]=1
    ans=1
    for h in range(1,n):
        for i in range(n-h):
            j=i+h
            x,y=L[i+1,j],R[i,j-1]
            L[i,j],R[i,j]=(max(x,y+1),max(y,x+1)) if (i,j) in red else (x,y)
            ans=max(ans,L[i,j],R[i,j])
    return ans
if mode=="control":
    rows=[int(x,16) for x in """550007e 27fc 5500078 27f0 27e0 5500040
    5500000 ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000 f0000
    2ae0000 2ac0000 2a80000 2a00000 7e00000 7c00000 7800000 7000000
    6000000 4000000 0""".split()]
    red={(i,j) for i,j in E if rows[i]>>j&1}
    before=len(red)
    for edge in E:
        if edge in red: continue
        red.add(edge)
        if maxred(red)>8: red.remove(edge)
    assert maxred(red)==8
    assert all(maxred(red|{e})>=9 for e in E if e not in red)
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve(assumptions=[-e if ij in red else e for ij,e in E.items()])
    print("K27 control red edges before/after saturation:",before,len(red),flush=True)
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
            print("lexicographic blue mask",hex(mask),"subset counts",nine,lo,hi,four,cyc,flush=True)
            assert (nine,lo,hi,four,cyc)==(6906900,0,0,20475,0)
            (W/(case+".witness")).write_text(hex(mask)+"\n")
        else:
            s.prfile.seek(0)
            with raw.open("wb") as out: shutil.copyfileobj(s.prfile,out)
else:
    count=0
    root=empty=False
    h=hashlib.sha256()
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
            out.write(line)
            h.update(line)
            count+=1
            if not xs:
                empty=True
                break
            if not root:
                root=not s.add_clause(xs,no_return=False)
                live[tuple(sorted(xs))]=xs
                if count%40000==0 and not root:
                    s.delete()
                    s=Minisat22(bootstrap_with=F)
                    for c in live.values():
                        if not s.add_clause(c,no_return=False):
                            root=True
                            break
    s.delete()
    assert empty
    (W/(case+".checked")).write_text(f"{count} {h.hexdigest()}\n")
    print(case,"CHECKED RUP additions",count,"sha256",h.hexdigest(),flush=True)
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

if run("control","-",15):
    for case,budget in (("BB",115),("m2",65),("b1",75)):
        if end-time.monotonic()<2: break
        if run("solve",case,budget):
            if (w/(case+".witness")).exists(): break
            run("check",case,135)
print("Checked this run:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
