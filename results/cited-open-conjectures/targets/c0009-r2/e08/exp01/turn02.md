```python
import sys, subprocess, time, gzip, hashlib, shutil
from pathlib import Path

w = Path("p9c4-yldu56j1").resolve()
assert (w/"experiment.py").is_file()
p = w/"strengthened.py"
p.write_text(r'''
import sys, time, gzip, hashlib, shutil
from itertools import combinations
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType
from experiment import W, instance, direct, formula

def strengthen(n,E,top,F):
    # For each diagonal i<j, all common blue neighbors must be in (i,j),
    # or all outside: one of each gives precisely a blue perimeter.
    D = {}
    for e in E:
        top += 1
        D[e] = top   # true permits inside; false permits outside
    for i,j,k in combinations(range(n),3):
        F.extend(([-E[i,j],-E[j,k],D[i,k]],
                  [-E[i,j],-E[i,k],-D[j,k]],
                  [-E[i,k],-E[j,k],-D[i,j]]))

    # Orient a blue ij, i<j, as i->j if D is false and j->i otherwise.
    # Every blue triangle i<j<k is then i->j->k->i. Thus each in- and
    # out-neighborhood is a red clique, and has size at most eight.
    ins = [[] for _ in range(n)]
    outs = [[] for _ in range(n)]
    for (i,j),e in E.items():
        d = D[i,j]
        for u,v,sgn in ((i,j,-d),(j,i,d)):
            top += 1
            q = top
            F.extend(([-q,e],[-q,sgn],[-e,-sgn,q]))
            outs[u].append(q)
            ins[v].append(q)
    for lits in ins+outs:
        c = CardEnc.atmost(lits,8,top_id=top,encoding=EncType.seqcounter)
        top = c.nv
        F.extend(c.clauses)

    # Sum L(i,j)-L(i+1,j) and R(i,j)-R(i,j-1) over pairs.
    # Each red pair contributes >=2, each blue pair >=0; the telescoped
    # sum is <=2*sum_j min(j,7). This works on every induced interval.
    # Use only the global inequality here.
    redmax = sum(min(j,7) for j in range(n))
    c = CardEnc.atmost([-e for e in E.values()],redmax,
                       top_id=top,encoding=EncType.kmtotalizer)
    F.extend(c.clauses)
    return c.nv

def load(b):
    E,top,F = instance(b)
    top = strengthen(28,E,top,F)
    return E,top,F

def verify(src,dst,F):
    count = 0
    done = False
    h = hashlib.sha256()
    with Minisat22(bootstrap_with=F) as s, src.open("rb") as pf, gzip.open(dst,"wb",compresslevel=1) as out:
        for line in pf:
            if line.startswith(b"d "): continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            ok,_ = s.propagate(assumptions=[-x for x in xs])
            if ok and s.get_status() is not False:
                raise RuntimeError(("not RUP", count+1, xs))
            count += 1
            out.write(line)
            h.update(line)
            if not xs:
                done = True
                break
            s.add_clause(xs)
    assert done
    return count,h.hexdigest()

def run(b):
    E,top,F = load(b)
    name = "strong"+str(b)
    print("branch",b,"variables",top,"clauses",len(F),flush=True)
    t = time.monotonic()
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        sat = s.solve()
        print(name,"SAT" if sat else "UNSAT (unchecked)",
              s.accum_stats()["conflicts"],round(time.monotonic()-t,2),flush=True)
        if sat:
            pos = {x for x in s.get_model() if x>0}
            blue = {e for e,x in E.items() if x in pos}
            mask = hex(sum(1<<(E[e]-1) for e in blue))
            print("lexicographic blue mask:",mask,flush=True)
            assert direct(28,blue)==(0,0,0)
            (W/(name+".witness")).write_text(mask+"\n")
        else:
            s.prfile.seek(0)
            tmp = W/(name+".partial")
            with tmp.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
            tmp.replace(W/(name+".drup"))

if __name__=="__main__":
    if sys.argv[1]=="control":
        E,top,F = formula(27)
        strengthen(27,E,top,F)
        rows=[int(x,16) for x in """550007e 27fc 5500078 27f0 27e0 5500040 5500000
        ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000
        2a80000 2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0""".split()]
        with Minisat22(bootstrap_with=F) as s:
            assert s.solve(assumptions=[-e if rows[i]>>j&1 else e for (i,j),e in E.items()])
        print("Strengthened formula admits the K27 control",flush=True)
    elif sys.argv[1]=="run":
        run(int(sys.argv[2]))
    else:
        b=int(sys.argv[2])
        name="strong"+str(b)
        src=W/(name+".drup")
        count,h=verify(src,W/(name+".rup.gz"),load(b)[2])
        (W/(name+".checked")).write_text(f"{count} {h}\n")
        src.unlink()
        print(name,"CHECKED RUP additions",count,"sha256",h,flush=True)
''')
def invoke(*args, limit):
    try:
        subprocess.run([sys.executable,"-u",str(p),*map(str,args)],
                       check=True, timeout=limit)
    except subprocess.TimeoutExpired:
        print(*args,"time slice exhausted (unresolved)",flush=True)

invoke("control",limit=12)
end = time.monotonic()+270
for b, allowance in ((4,135),(3,80),(2,35),(1,20)):
    remain=end-time.monotonic()
    if remain<2: break
    invoke("run",b, limit=min(allowance,remain))
    if (w/f"strong{b}.witness").exists(): break
    remain=end-time.monotonic()
    if (w/f"strong{b}.drup").exists() and remain>2:
        invoke("check",b,limit=min(45,remain))
print("Retained:",sorted(f.name for f in w.iterdir()),flush=True)
```
