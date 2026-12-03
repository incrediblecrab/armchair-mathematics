```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="p10c3_rooted_", dir=".")).resolve()
print("Artifacts:", work, flush=True)
src = r'''
from pathlib import Path
from itertools import combinations, permutations
from hashlib import sha256
from threading import Timer
import shutil, sys, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

W = Path(__file__).resolve().parent
n = 22
V = range(n)
pairs = list(combinations(V, 2))
patterns = [(0,) + p for p in permutations(range(1,5)) if p[0] < p[-1]]
assert len(patterns) == 12

def digest(path):
    with path.open("rb") as f:
        import hashlib
        return hashlib.file_digest(f, "sha256").hexdigest()

def build():
    f, pool = CNF(), IDPool()
    var, add = pool.id, f.append
    x = {e: var(("blue", *e)) for e in pairs}
    def edge(a,b):
        return x[min(a,b), max(a,b)]
    for i,j,k in combinations(V,3):
        add([-x[i,j], -x[i,k], -x[j,k]])

    # Saturation: each red edge has a common blue neighbor.
    for i,j in pairs:
        ws = []
        for h in V:
            if h in (i,j):
                continue
            w = var(("common",i,j,h))
            ws.append(w)
            add([-w,edge(i,h)])
            add([-w,edge(j,h)])
            add([-edge(i,h),-edge(j,h),w])
        add([x[i,j], *ws])
    for i in V:
        f.extend(CardEnc.atmost([edge(i,j) for j in V if i != j],
                                 bound=9, vpool=pool, encoding=EncType.seqcounter).clauses)

    # I[k,d,i,j]: a k-path starts at the indicated end of [i,j]
    # (d=0: i; d=1: j) and lies in the interval.
    # O[k,d,i,j]: a k-path ends at that vertex, with previous vertex
    # >=j for d=0 or <=i for d=1; the path has zigzagged inward.
    # Forward implications suffice: actual paths force their indicators.
    I, O = {}, {}
    for k in range(2,11):
        for d in (0,1):
            for i,j in pairs:
                for outer,A in ((False,I),(True,O)):
                    if outer:
                        same, opp = ((i,n-j) if d==0 else (n-1-j,i+1))
                        if same < (k-1)//2 or opp < k//2:
                            continue
                        ci,cj = ((i,j+1) if d==0 else (i-1,j))
                        hi,hj = ((i-1,j) if d==0 else (i,j+1))
                    else:
                        if j-i+1 < k:
                            continue
                        ci,cj = ((i,j-1) if d==0 else (i+1,j))
                        hi,hj = ((i+1,j) if d==0 else (i,j-1))
                    if k < 10:
                        z = var(("O" if outer else "I",k,d,i,j))
                        A[k,d,i,j] = z
                        pos = [z]
                        if k>2:
                            add([-z,A[k-1,d,i,j]])
                    else:
                        pos = []
                    if k==2:
                        add([x[i,j],*pos])
                    else:
                        h = A.get((k-1,1-d,hi,hj))
                        if h is not None:
                            add([x[i,j],-h,*pos])
    for A,outer in ((I,False),(O,True)):
        for (k,d,i,j),z in A.items():
            if outer:
                ci,cj = ((i,j+1) if d==0 else (i-1,j))
            else:
                ci,cj = ((i,j-1) if d==0 else (i+1,j))
            c = A.get((k,d,ci,cj))
            if c is not None:
                add([-c,z])
    # Join at a single vertex. Strict separation of the other vertices
    # ensures that the two paths concatenate to an actual ten-vertex path.
    for (k,d,i,j),z in O.items():
        ci,cj = ((i,j-1) if d==0 else (i+1,j))
        t = I.get((11-k,d,ci,cj))
        if t is not None:
            add([-z,-t])

    # The four nonzero cycle positions are strictly increasing, not fixed.
    P = [{0:None}] + [{v:var(("slot",r,v)) for v in range(r,n-4+r)}
                       for r in range(1,5)]
    for r in range(1,5):
        row = list(P[r].values())
        add(row)
        for a,b in combinations(row,2):
            add([-a,-b])
        if r>1:
            for i,a in P[r-1].items():
                for j,b in P[r].items():
                    if i>=j:
                        add([-a,-b])
    Z = {(r,s):var(("slot_edge",r,s)) for r,s in combinations(range(5),2)}
    for (r,s),z in Z.items():
        for i,a in P[r].items():
            for j,b in P[s].items():
                if i<j:
                    guard = ([-a] if r else []) + [-b]
                    add([*guard,-z,x[i,j]])
                    add([*guard,z,-x[i,j]])
    selectors = []
    for p in patterns:
        t = var(("order",p))
        selectors.append(t)
        cyc = {tuple(sorted((p[h-1],p[h]))) for h in range(5)}
        for e,z in Z.items():
            add([-t,z if e in cyc else -z])
    add(selectors)
    return f, selectors

def recount(model):
    blue = {e for h,e in enumerate(pairs,1) if h in model}
    def b(i,j):
        return (min(i,j),max(i,j)) in blue
    t = (0,9,1,8,2,7,3,6,4,5)
    orders = (t,tuple(9-i for i in t))
    hits = [0,0]
    subsets = 0
    for s in combinations(V,10):
        subsets += 1
        for d,p in enumerate(orders):
            hits[d] += not any(b(s[a],s[c]) for a,c in zip(p,p[1:]))
    triples = triangles = 0
    for i,j,k in combinations(V,3):
        triples += 1
        triangles += b(i,j) and b(i,k) and b(j,k)
    print("blue =",sorted(blue),flush=True)
    print("ten-subsets, red identity, red reflection, triples, blue triangles:",
          subsets,*hits,triples,triangles,flush=True)
    assert (subsets,*hits,triples,triangles)==(646646,0,0,1540,0)

def verify(cnf,proof):
    f = CNF(from_file=str(cnf))
    count = 0
    with Minisat22(bootstrap_with=f.clauses) as chk, proof.open("rb") as pf:
        root_conflict = False
        for line in pf:
            s = line.split()
            if not s or s[0] == b"d":
                continue
            c = list(map(int,s))
            assert c.pop()==0
            if not root_conflict:
                ok,_ = chk.propagate(assumptions=[-lit for lit in c])
                if ok:
                    raise ValueError(("not RUP", count+1,c))
            count += 1
            if not c:
                print("Verified RUP additions through empty clause:",count,flush=True)
                return
            if not root_conflict:
                root_conflict = not chk.add_clause(c,no_return=False)
    raise ValueError("no verified empty clause")

def run(branch=-1, seconds=215):
    f, selectors = build()
    if branch >= 0:
        f.append([selectors[branch]])
    tag = "joint" if branch < 0 else "order%d"%branch
    cnf,proof = W/(tag+".cnf"),W/(tag+".drup")
    f.to_file(str(cnf))
    print(tag,"variables",f.nv,"clauses",len(f.clauses),"CNF sha256",digest(cnf),flush=True)
    start = time.monotonic()
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer = Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"SAT status",ans,"seconds",round(time.monotonic()-start,2),
              s.accum_stats(),flush=True)
        if ans is True:
            recount(set(s.get_model()))
        else:
            target = proof if ans is False else W/(tag+".partial")
            s.prfile.seek(0)
            with target.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
            print(target.name,"bytes",target.stat().st_size,"sha256",digest(target),flush=True)
    if ans is False and time.monotonic()-start < 65:
        verify(cnf,proof)

if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="verify":
        tag=sys.argv[2]
        verify(W/(tag+".cnf"),W/(tag+".drup"))
    else:
        run(*map(int,sys.argv[1:]))
'''
script = work / "experiment.py"
script.write_text(src, encoding="ascii")
import subprocess, sys
subprocess.run([sys.executable, "-u", str(script)], check=True)
```
