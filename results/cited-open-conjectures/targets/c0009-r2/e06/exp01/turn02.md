```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

out = Path("/home/runner/work/_temp/w/ramsey84-wwp2pi2o")
if not (out / "base.cnf").is_file():
    out = Path(mkdtemp(prefix="ramsey84-", dir=".")).resolve()
print("Artifacts:", out, flush=True)

src = r'''
from itertools import combinations, pairwise
from pathlib import Path
from threading import Timer
from time import monotonic
import gzip, hashlib, shutil
from pysat.formula import CNF
from pysat.solvers import Glucose4, Minisat22

edges = list(combinations(range(24), 2))
B = {e:k for k,e in enumerate(edges,1)}
walk = (0,10,1,9,4,8,6,7)
split = [B[tuple(sorted(e))] for e in pairwise(walk)]
orient = ((0,7,1,6,2,5,3,4), (7,0,6,1,5,2,4,3))
def units(r):
    return [-x for x in split[:r-1]] + [split[r-1]]

def build(out):
    base = out / "base.cnf"
    if not base.exists():
        C = [[-B[i,j],-B[j,k],-B[k,l],-B[i,l]]
             for i,j,k,l in combinations(range(24),4)]
        T = {}
        nv = len(B)
        for d in range(1,24):
            for i in range(24-d):
                j=i+d
                for s in (0,1):
                    carry = (i,j-1) if s==0 else (i+1,j)
                    inner = (i+1,j) if s==0 else (i,j-1)
                    for h in range(2,min(7,d+1)+1):
                        nv+=1
                        T[s,i,j,h]=nv
                        if h>2: C.append([-nv,T[s,i,j,h-1]])
                        if h<=d: C.append([-T[s,*carry,h],nv])
                        if h==2: C.append([B[i,j],nv])
                        else: C.append([B[i,j],-T[1-s,*inner,h-1],nv])
                    if d>=7: C.append([B[i,j],-T[1-s,*inner,7]])
        CNF(from_clauses=C).to_file(str(base))
    f = CNF(from_file=str(base))
    assert (f.nv,len(f.clauses)) == (2938,18120)
    # A diagonal cannot have common blue neighbors on BOTH open arcs:
    # those neighbors together with its endpoints give a blue perimeter.
    for i,j in edges:
        if j==i+1 or (i,j)==(0,23):
            continue
        diag=f.nv+1
        for k in range(24):
            if k not in (i,j):
                a,b=sorted((i,k))
                c,d=sorted((j,k))
                f.append([-B[a,b],-B[c,d],diag if i<k<j else -diag])
    # Redundant direct path clauses for spans <= 11.
    for lo in range(24):
        for hi in range(lo+7,min(24,lo+12)):
            for interior in combinations(range(lo+1,hi),6):
                v=(lo,*interior,hi)
                for order in orient:
                    f.append([B[tuple(sorted((v[a],v[b])))] for a,b in pairwise(order)])
    return f

def certify(out,model,r):
    pos=set(v for v in model if v>0)
    mask=sum(1<<k for k in range(len(edges)) if k+1 in pos)
    print("CANDIDATE branch",r,"mask",hex(mask),flush=True)
    (out/"candidate.txt").write_text(hex(mask)+"\n")
    blue=[[0]*24 for _ in range(24)]
    for k,(i,j) in enumerate(edges):
        blue[i][j]=blue[j][i]=(mask>>k)&1
    assert all((u>0)==(abs(u) in pos) for u in units(r))
    direct=reflected=n8=cycles=n4=0
    for a,b,c,d,e,f,g,h in combinations(range(24),8):
        n8+=1
        direct+=not (blue[a][h] or blue[h][b] or blue[b][g] or blue[g][c]
                     or blue[c][f] or blue[f][d] or blue[d][e])
        reflected+=not (blue[h][a] or blue[a][g] or blue[g][b] or blue[b][f]
                        or blue[f][c] or blue[c][e] or blue[e][d])
    for a,b,c,d in combinations(range(24),4):
        n4+=1
        cycles+=blue[a][b]*blue[b][c]*blue[c][d]*blue[d][a]
    print("blue edges",mask.bit_count(),"8-subsets/direct/reflected",n8,direct,reflected,
          "4-subsets/perimeters",n4,cycles,flush=True)
    assert (n8,direct,reflected,n4,cycles)==(735471,0,0,10626,0)
    (out/"counterexample.txt").write_text(hex(mask)+"\n")

def run(out,f,r,seconds):
    formula=f.clauses+[[v] for v in units(r)]
    t=monotonic()
    with Glucose4(bootstrap_with=formula,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try:
            res=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("branch",r,"status",res,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t,2),flush=True)
        if res is True:
            certify(out,s.get_model(),r)
        elif res is False:
            target=out/f"strengthened-{r}.drup.gz"
            s.prfile.seek(0)
            with gzip.open(target,"wb",compresslevel=1) as g:
                shutil.copyfileobj(s.prfile,g,1024*1024)
                # Checked by replay, not trusted as a solver verdict.
                g.write(b"\n0\n")
            print("retained",target.name,"compressed bytes",target.stat().st_size,flush=True)
        return res

def replay(out,f,r):
    target=out/f"strengthened-{r}.drup.gz"
    additions=0
    with Minisat22() as ck, gzip.open(target,"rb") as stream:
        ok=True
        for c in f.clauses+[[v] for v in units(r)]:
            if not ck.add_clause(c,no_return=False):
                ok=False
                break
        for line in stream:
            if not line.strip() or line.startswith(b"d"):
                continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            if ok and ck.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError((r,additions+1,c))
            additions+=1
            if not c:
                print("REPLAYED branch",r,"RUP additions",additions,
                      "gzip SHA256",hashlib.file_digest(open(target,"rb"),"sha256").hexdigest(),
                      flush=True)
                return additions
            if ok:
                ok=ck.add_clause(c,no_return=False)
    raise ValueError("missing empty clause")
'''
(out / "experiment.py").write_text(src)
exec(compile(src, str(out / "experiment.py"), "exec"))
f = build(out)
f.to_file(str(out / "strengthened.cnf"))
print("strengthened variables/clauses", f.nv, len(f.clauses), flush=True)
start = monotonic()
done = []
for r,limit in [(5,65),(4,65),(3,50),(2,35),(1,35)]:
    result = run(out,f,r,min(limit,max(1,245-(monotonic()-start))))
    if result is True:
        break
    if result is False:
        done.append(r)
    if monotonic()-start >= 245:
        break
for r in done:
    if monotonic()-start < 230 or (out / f"strengthened-{r}.drup.gz").stat().st_size < 3000000:
        replay(out,f,r)
```
