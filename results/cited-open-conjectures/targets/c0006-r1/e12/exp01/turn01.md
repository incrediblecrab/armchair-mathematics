```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

work = Path(mkdtemp(prefix="mc4-ap9-", dir="."))
job = work / "repair.py"
job.write_text(r'''
from hashlib import sha256
from itertools import combinations
from functools import reduce
from operator import or_
from pathlib import Path
from threading import Timer
from time import monotonic
from math import comb
from shutil import copyfileobj
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
work = Path(__file__).parent
n = 28
V = range(n)
pairs = list(combinations(V, 2))
packets = (("67",1),("34",3),("45",4),("24",1),("23",4),
           ("12",3),("13",1),("17",4),("56",4),("67",3))
types = [set(p) for p,m in packets for _ in range(m)]
seed = "".join("1" if types[i].isdisjoint(types[j]) else "0" for i,j in pairs)

def inspect(bits):
    assert len(bits) == comb(n,2) and set(bits) <= {"0","1"}
    r = [[False]*n for _ in V]
    for (i,j), bit in zip(pairs,bits):
        r[i][j] = r[j][i] = bit == "1"
    red = sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
              for a,b,c,d in combinations(V,4))
    blue = []
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        if not (r[a][i] or r[i][b] or r[b][h] or r[h][c] or
                r[c][g] or r[g][d] or r[d][f] or r[f][e]):
            blue.append((a,b,c,d,e,f,g,h,i))
    return red, blue

red, paths = inspect(seed)
assert (red,len(paths)) == (0,115)
cover = [sum(1<<p for p,P in enumerate(paths) if v in P) for v in V]
full = (1<<len(paths))-1
print("seed: red", red, "/", comb(n,4), "blue", len(paths), "/", comb(n,9))
print("selector sets hitting all seed paths, by exact size 0..5:",
      [sum(reduce(or_, (cover[v] for v in S), 0) == full
           for S in combinations(V,t)) for t in range(6)], flush=True)

E = {p:e for e,p in enumerate(pairs,1)}  # positive = red
sel = [len(E)+1+i for i in V]
cnf = CardEnc.atmost(sel,bound=budget,encoding=EncType.seqcounter)
clauses = cnf.clauses
top = cnf.nv
for (i,j),bit in zip(pairs,seed):
    e = E[i,j]
    clauses.append([sel[i],sel[j],e if bit=="1" else -e])
for P in paths:
    clauses.append([sel[i] for i in P])
    a,b,c,d,e,f,g,h,i = P
    clauses.append([E[a,i],E[b,i],E[b,h],E[c,h],E[c,g],E[d,g],E[d,f],E[e,f]])
for a,b,c,d in combinations(V,4):
    clauses.append([-E[a,b],-E[b,c],-E[c,d],-E[a,d]])

# U[t,i,j]: a blue outside-in suffix of t edges fits in [i,j],
# starting at j for odd t, at i for even t. Only implications are needed.
U = {}
for t in range(1,9):
    for i,j in pairs:
        if j-i < t:
            continue
        take = [E[i,j]]
        if t > 1:
            inner = (i,j-1) if t%2 else (i+1,j)
            take.append(-U[t-1,*inner])
        if t == 8:
            clauses.append(take)
            continue
        top += 1
        U[t,i,j] = top
        clauses.append(take+[top])
        if j-i > t:
            smaller = (i+1,j) if t%2 else (i,j-1)
            clauses.append([-U[t,*smaller],top])

header = f"p cnf {top} {len(clauses)}\n"
digest = sha256(header.encode())
for C in clauses:
    digest.update((" ".join(map(str,C))+" 0\n").encode())
print("budget",budget,"CNF",top,len(clauses),"sha256",digest.hexdigest(),flush=True)
proof = work / f"b{budget}.drup"

if not globals().get("check_only",False):
    with Glucose4(bootstrap_with=clauses,with_proof=True) as g:
        g.set_phases([E[p] if bit=="1" else -E[p] for p,bit in zip(pairs,seed)]
                     + [-s for s in sel])
        timer = Timer(max(0.1,296-(monotonic()-start)),g.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("budget",budget,"solver",ans,"elapsed",round(monotonic()-start,2),
              "stats",g.accum_stats(),flush=True)
        if ans is True:
            pos = set(g.get_model())
            bits = "".join("1" if E[p] in pos else "0" for p in pairs)
            S = {v for v in V if sel[v] in pos}
            assert len(S)<=budget
            assert all(i in S or j in S or x==y
                       for (i,j),x,y in zip(pairs,seed,bits))
            R,B = inspect(bits)
            print("selected (1-based)",sorted(v+1 for v in S),"edge bits",bits,
                  "red",R,"/",comb(n,4),"blue",len(B),"/",comb(n,9),flush=True)
            assert R==0 and not B
        elif ans is False:
            g.prfile.seek(0)
            with proof.open("wb") as out:
                copyfileobj(g.prfile,out)
        else:
            print("UNKNOWN; no exclusion",flush=True)

if globals().get("check_only",False) or ans is False:
    # Ignore deletions: each addition must pass reverse unit propagation
    # against the axioms and previously checked additions, without search.
    additions = 0
    prefix = sha256()
    checked = False
    with Minisat22(bootstrap_with=clauses) as ck, proof.open("rb") as f:
        for line in f:
            if line.startswith(b"d ") or not line.strip():
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0 and all(0<abs(x)<=top for x in row[:-1])
            C = row[:-1]
            consistent,_ = ck.propagate(assumptions=[-x for x in C])
            assert not consistent, ("non-RUP addition", additions+1, C)
            additions += 1
            prefix.update(line)
            if not C or not ck.add_clause(C,no_return=False):
                checked = True
                break
            if additions%1000==0 and monotonic()-start > 293:
                break
        if not checked:
            checked = not ck.propagate()[0]
    print("budget",budget,"RUP checked to contradiction",checked,
          "additions",additions,"prefix sha256",prefix.hexdigest(),
          "proof bytes",proof.stat().st_size,flush=True)
''')
print("Reusable job:", job, flush=True)
runpy.run_path(str(job), init_globals={"budget": 3})
```
