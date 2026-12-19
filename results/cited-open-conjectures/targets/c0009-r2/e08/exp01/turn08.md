```python
import sys, subprocess, tempfile, time
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-profile-", dir=".")).resolve()
p = w / "replay.py"
p.write_text(r'''
import sys, gzip, hashlib, shutil, time
from itertools import combinations, product
from pathlib import Path
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

W = Path(__file__).resolve().parent
action, case = sys.argv[1:]
profile = W/"profiles.txt"

if action=="profiles":
    # Neighbors of u are typed O/I by blue orientation. In circular order
    # after u, a blue edge among neighbors can only go from an earlier O
    # to a later I. All other pairs are forced red. Project exact inward
    # ranks of that forced-red graph onto four neighbor counts:
    # (out before u, in before u, out after u, in after u).
    valid = set()
    for m in range(17):
        words = np.arange(1<<m,dtype=np.uint32)
        pop = np.array([int(x).bit_count() for x in words],dtype=np.int8)
        words = words[(pop<=8)&(m-pop<=8)]
        bits = [((words>>i)&1).astype(bool) for i in range(m)]
        total = np.zeros(len(words),dtype=np.int8)
        for z in bits: total += z
        pre = np.zeros_like(total)
        for g in range(m+1):
            # In natural order the circular scan is [g,m) then [0,g).
            L = [np.ones(len(words),dtype=np.int8) for _ in range(m)]
            R = L.copy()
            ok = np.ones(len(words),dtype=bool)
            for h in range(1,m):
                LL, RR = [], []
                for i in range(m-h):
                    j = i+h
                    blue_possible = (bits[j]&~bits[i] if i<g<=j
                                     else bits[i]&~bits[j])
                    x,y = L[i+1],R[i]
                    ll = np.where(blue_possible,x,np.maximum(x,y+1))
                    rr = np.where(blue_possible,y,np.maximum(y,x+1))
                    ok &= (ll<=8)&(rr<=8)
                    LL.append(ll)
                    RR.append(rr)
                L,R = LL,RR
            key = pre.astype(np.int16)*17+total
            for z in np.unique(key[ok]):
                x,t = divmod(int(z),17)
                valid.add((x,g-x,t-x,m-g-t+x))
            if g<m: pre += bits[g]
    bad = []
    for q in product(range(9),repeat=4):
        if q in valid: continue
        if all(tuple(x-(i==j) for j,x in enumerate(q)) in valid
               for i in range(4) if q[i]):
            bad.append(q)
    profile.write_text("".join(" ".join(map(str,q))+"\n" for q in bad))
    print("Exact four-count profiles:",len(valid),"minimal forbidden:",len(bad),
          "feasible at degrees 15,16:",*[sum(sum(q)==m for q in valid) for m in (15,16)],flush=True)
    print("First 20 minimal forbidden profiles:",bad[:20],flush=True)
    sys.exit()

n = 27 if action=="control" else 28
E = {e:i for i,e in enumerate(combinations(range(n),2),1)}
top = len(E)
F, ranks = [],{}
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
                ranks[s,i,i+h,k]=var()
for (i,j),e in E.items():
    for s in (0,1):
        a,b = (i+1,j) if s==0 else (i,j-1)
        c,d = (i,j-1) if s==0 else (i+1,j)
        for k in range(2,10):
            q,skip,take=ge(s,i,j,k),ge(s,a,b,k),ge(1-s,c,d,k-1)
            add(neg(skip),q)
            add(e,neg(take),q)
            add(neg(q),skip,-e)
            add(neg(q),skip,take)
            add(neg(q),ge(s,i,j,k-1))
for a,b,c,d in combinations(range(n),4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
D={e:var() for e in E}
for a,b,c in combinations(range(n),3):
    add(-E[a,b],-E[b,c],D[a,c])
    add(-E[a,b],-E[a,c],-D[b,c])
    add(-E[a,c],-E[b,c],-D[a,b])
Q={}
for (i,j),e in E.items():
    for u,v,sgn in ((i,j,-D[i,j]),(j,i,D[i,j])):
        q=var()
        add(-q,e)
        add(-q,sgn)
        add(-e,-sgn,q)
        Q[u,v]=q

def prefix(items):
    states=[[True]+[False]*8]
    for v in items:
        prev=states[-1]
        curr=[True]
        for k in range(1,9):
            if prev[k-1] is False:
                curr.append(False)
            else:
                q=var()
                curr.append(q)
                add(neg(prev[k]),q)
                add(-v,neg(prev[k-1]),q)
                add(-q,prev[k],v)
                add(-q,prev[k],prev[k-1])
        add(-v,neg(prev[8]))
        states.append(curr)
    return states

bad=[tuple(map(int,line.split())) for line in profile.read_text().splitlines()]
for u in range(n):
    arms=[]
    for rev in (False,True):
        states=[]
        for vs in (list(range(u)),list(range(n-1,u,-1))):
            states.append(prefix([Q[v,u] if rev else Q[u,v] for v in vs]))
        arms.append(states)
    groups=[arms[0][0][-1],arms[1][0][-1],arms[0][1][-1],arms[1][1][-1]]
    for q in bad:
        add(*(neg(st[k]) for st,k in zip(groups,q)))
    # Full red clique in a blue neighborhood: its central gap must be
    # empty or contain u. Any v in that gap needs blue edges to both
    # middle clique members, one for each orientation of the nine-path.
    # Otherwise u and v together with those two members form a perimeter.
    for rev in (False,True):
        l,r=arms[int(rev)]
        for vs,st,opp,mid in ((list(range(u)),l,r,l[-1]),
                              (list(range(n-1,u,-1)),r,l,r[-1])):
            for t,v in enumerate(vs):
                member=Q[v,u] if rev else Q[u,v]
                # Four members before v on this arm, four past v (possibly
                # on the opposite arm). If any member lies strictly
                # between v and u, the central gap does not contain u.
                # If only h<4 members lie on the opposite arm, at least
                # 4-h must be on the remaining part of this arm.
                for h in range(4):
                    # Arm total >= 8-h, opposite >= h, and exactly four
                    # before v force those remaining members past v.
                    add(neg(st[t][4]),st[t][5],member,
                        neg(mid[8-h]),neg(opp[-1][h]))
redcap=sum(min(j,7) for j in range(n))
c=CardEnc.atmost([-e for e in E.values()],redcap,top_id=top,encoding=EncType.kmtotalizer)
F.extend(c.clauses)

if action=="control":
    rows=[int(x,16) for x in """550007e 27fc 5500078 27f0 27e0
    5500040 5500000 ef00 ee00 fc00 3e800 ff000 2afe000 2c000
    20f8000 f0000 2ae0000 2ac0000 2a80000 2a00000 7e00000
    7c00000 7800000 7000000 6000000 4000000 0""".split()]
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve(assumptions=[-e if rows[i]>>j&1 else e for (i,j),e in E.items()])
    print("K27 control accepted",flush=True)
    sys.exit()

units=[-E[0,27],-E[1,27],E[1,26]]
if case=="m2": units.append(E[0,26])
else:
    units.extend([-E[0,26],E[1,25],E[2,26]])
    units.append(E[2,25] if case=="BBB" else -E[2,25])
F.extend([x] for x in units)
raw=W/(case+".drup")
if action=="solve":
    t=time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat=s.solve()
        print(case,"SAT" if sat else "UNSAT (unchecked)",
              s.accum_stats()["conflicts"],"conflicts",round(time.monotonic()-t,2),"seconds",flush=True)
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

if run("profiles","-",45) and run("control","-",12):
    for case,budget in (("BBR",62),("BBB",75),("m2",65)):
        if end-time.monotonic()<2: break
        if run("solve",case,budget):
            if (w/(case+".witness")).exists(): break
            run("check",case,95)
print("Checked this run:",[x.stem for x in sorted(w.glob("*.checked"))],flush=True)
```
