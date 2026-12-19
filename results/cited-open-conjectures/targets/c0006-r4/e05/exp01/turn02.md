```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from shutil import copyfileobj
import hashlib
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-height-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00

def base(n):
    v = range(n)
    pool = IDPool()
    x = {e: pool.id(("edge", *e)) for e in combinations(v, 2)}
    c = [[-x[a,b], -x[b,d], -x[d,e], -x[a,e]]
         for a,b,d,e in combinations(v, 4)]
    f = {}
    for t in range(2, 9):
        left = t % 2 == 0
        for w in range(t, n + 1):
            for a in range(n - w + 1):
                b = a + w - 1
                z = f[t,a,b] = pool.id(("flag",t,a,b))
                skip = ([] if w == t else
                        [f[t,a,b-1] if left else f[t,a+1,b]])
                suffix = ([] if t == 2 else
                          [f[t-1,a+1,b] if left else f[t-1,a,b-1]])
                if skip:
                    c.append([-skip[0], z])
                c.append([x[a,b], *[-s for s in suffix], z])
                c.append([-z, *skip, -x[a,b]])
                if suffix:
                    c.append([-z, *skip, suffix[0]])
    c.extend([[-f[8,a,n-1]] for a in range(n-7)])
    return pool, x, c

def counts(n, mask):
    r = [[0]*n for _ in range(n)]
    for bit,(i,j) in enumerate(combinations(range(n),2)):
        r[i][j] = (mask >> bit) & 1
    mc = sum(r[a][b] and r[b][c] and r[c][d] and r[a][d]
             for a,b,c,d in combinations(range(n),4))
    ap = sum(not (r[a][h] or r[b][h] or r[b][g] or r[c][g] or
                  r[c][f] or r[d][f] or r[d][e])
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return mc, comb(n,4), ap, comb(n,8)

def upper_height(pool,x,c,n,H):
    # Assigning ranks 1..H strictly increasing along every forward red edge
    # is equivalent to there being no red increasing path on H+1 vertices.
    rank = [[pool.id(("rank",i,s)) for s in range(min(i+1,H))]
            for i in range(n)]
    for i, row in enumerate(rank):
        c.append(row[:])
        c.extend([[-u,-v] for u,v in combinations(row,2)])
        for s in range(1,len(row)):
            # True longest-path ranks always have an earlier rank s-1.
            c.append([-row[s], *[rank[j][s-1] for j in range(i)
                                 if len(rank[j]) >= s]])
    for (i,j),e in x.items():
        for s,u in enumerate(rank[i]):
            c.append([-e,-u,*rank[j][s+1:]])
    # An equal-rank class is a blue clique, hence has at most 7 vertices.
    for s in range(H):
        col = [row[s] for row in rank if s < len(row)]
        if len(col) > 7:
            c.extend(CardEnc.atmost(col,7,vpool=pool,
                                    encoding=EncType.seqcounter).clauses)

def check_trace(c,proof,deadline):
    adds = dels = 0
    with Minisat22(bootstrap_with=c) as chk, proof.open("rb") as fp:
        root = False
        for no,line in enumerate(fp,1):
            if line.startswith(b"d "):
                dels += 1
                continue
            q = list(map(int,line.split()))
            assert q and q.pop() == 0
            if not root:
                ok,_ = chk.propagate(assumptions=[-u for u in q])
                assert not ok, ("non-RUP",no,q)
                root = not chk.add_clause(q,no_return=False)
            adds += 1
            if not q:
                return True,adds,dels
            if adds % 2000 == 0 and monotonic() >= deadline:
                return False,adds,dels
    return False,adds,dels

def trial(n,kind,H,seconds):
    pool,x,c = base(n)
    if kind == "path":
        # Any H-vertex red increasing path induces this instance on its
        # own vertices, regardless of the positions of all omitted vertices.
        assert H == n
        c.extend([[x[i,i+1]] for i in range(n-1)])
    else:
        upper_height(pool,x,c,n,H)
    tag = f"n{n}-{kind}{H}"
    print("BEGIN",tag,"vars",pool.top,"clauses",len(c),flush=True)
    with Glucose4(bootstrap_with=c,with_proof=True) as solver:
        if n == 25:
            solver.set_phases([x[e] if (hint>>i)&1 else -x[e]
                               for i,e in enumerate(combinations(range(24),2))])
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,ans,"conflicts",solver.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos = {v for v in solver.get_model() if v>0}
            m = sum(1<<i for i,e in enumerate(x) if x[e] in pos)
            ct = counts(n,m)
            print(tag,"mask",hex(m),"direct counts",ct,flush=True)
            assert ct[0] == ct[2] == 0
            if n == 25:
                (out/"witness.txt").write_text(f"{m:#x}\n{ct}\n")
        if ans is False:
            cnf = out/(tag+".cnf")
            with cnf.open("w") as fp:
                fp.write(f"p cnf {pool.top} {len(c)}\n")
                for q in c:
                    fp.write(" ".join(map(str,q))+" 0\n")
            proof = out/(tag+".drup")
            solver.prfile.seek(0)
            with proof.open("wb") as fp:
                copyfileobj(solver.prfile,fp)
            checked,adds,dels = check_trace(c,proof,min(start+280,monotonic()+14))
            with proof.open("rb") as fp:
                sha = hashlib.file_digest(fp,"sha256").hexdigest()
            print(tag,"checked_to_empty",checked,"checked_additions",adds,
                  "ignored_deletions",dels,"proof_bytes",proof.stat().st_size,
                  "sha256",sha,flush=True)
            if checked:
                (out/(tag+".checked")).write_text(f"{adds} {dels} {sha}\n")
    return ans

# Find the cutoff at which the vertices of a long red path alone force a target.
lo,hi = 3,26
todo = [16]
while hi-lo > 1 and monotonic()-start < 65:
    s = todo.pop() if todo else (lo+hi)//2
    ans = trial(s,"path",s,10)
    if ans is True:
        lo = s
        if s == 25:
            break
    elif ans is False:
        hi = s
    else:
        break
print("Red-path-only subproblems: largest feasible",lo,
      "smallest solver-infeasible",hi if hi<26 else None,flush=True)

# For N=25, height <=3 already gives at most 3*7=21 vertices.
# Solve cumulative low-height cases; these impose no placement of a marked path.
for H,budget in [(4,80),(5,85),(6,60)]:
    remaining = start+267-monotonic()
    if remaining < 4:
        break
    ans = trial(25,"atmost",H,min(budget,remaining))
    if ans is not False:
        break
```
