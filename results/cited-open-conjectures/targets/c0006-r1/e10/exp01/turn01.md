```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc5-ap7-"))
src = r'''
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from threading import Timer
import os, shutil, time
from pysat.solvers import Glucose4

W = "0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000"
here = Path(__file__).parent

def counts(bits, n):
    assert len(bits) == n*(n-1)//2 and set(bits) <= {"0","1"}
    r = [[0]*n for _ in range(n)]
    for (i,j), v in zip(combinations(range(n),2), bits):
        r[i][j] = int(v)
    red = sum(r[a][b] & r[b][c] & r[c][d] & r[d][e] & r[a][e]
              for a,b,c,d,e in combinations(range(n),5))
    blue = sum(not (r[a][g] | r[b][g] | r[b][f] | r[c][f] | r[c][e] | r[d][e])
               for a,b,c,d,e,f,g in combinations(range(n),7))
    return red, blue

def encode(n):
    E = {ij:t for t,ij in enumerate(combinations(range(n),2),1)}
    nv = len(E)
    F = []
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    # Forward implications suffice: every actual witness forces its state,
    # and setting precisely the witnessed states gives a valid extension.
    def step(old, *term):
        if old is None and len(term) == 1:
            return term[0]
        v = fresh()
        if old is not None:
            F.append([-old,v])
        F.append([-x for x in term]+[v])
        return v

    P = {}
    for i,j in E:
        if j-i >= 2 and (i >= 2 or j <= n-3):
            P[i,j] = fresh()
            for u in range(i+1,j):
                F.append([-E[i,u],-E[u,j],P[i,j]])
    for i,j in E:
        for h in range(i+2,j-1):
            F.append([-E[i,j],-P[i,h],-P[h,j]])
    redclauses = len(F)

    A,D,O,I = {},{},{},{}
    for g in range(6,n):
        prev = None
        for b in range(1,g-4):
            prev = A[b,g] = step(prev,-E[b-1,g])
    for b in range(1,n-5):
        prev = None
        for g in range(n-1,b+4,-1):
            prev = O[b,g-1] = step(prev,A[b,g],-E[b,g])

    for e in range(4,n-2):
        prev = None
        for c in range(e-2,1,-1):
            prev = D[c,e] = step(prev,-E[c+1,e])
    for c in range(2,n-4):
        prev = None
        for e in range(c+2,n-2):
            prev = I[c,e+1] = step(prev,D[c,e],-E[c,e])

    for f in range(5,n-1):
        prev = None
        for b in range(1,f-3):
            prev = step(prev,O[b,f],-E[b,f])
            c = b+1
            F.append([-prev,E[c,f],-I[c,f]])
    return E,nv,F,redclauses

def run():
    print("work",here,flush=True)
    print("native checkers", {p:shutil.which(p) for p in ("drat-trim","gratgen","lrat-check")})
    print("26 independent (red,blue)",counts(W,26),flush=True)
    E26,_,F26,_ = encode(26)
    hint26 = [v if bit=="1" else -v for v,bit in zip(E26.values(),W)]
    with Glucose4(bootstrap_with=F26) as test:
        assert test.solve(assumptions=hint26)
    E,nv,F,nr = encode(27)
    dimacs = ("p cnf %d %d\n"%(nv,len(F)) +
              "".join(" ".join(map(str,row))+" 0\n" for row in F)).encode()
    (here/"base.cnf").write_bytes(dimacs)
    print("unrestricted CNF",nv,len(F),"red clauses",nr,
          "edge variables",len(E),"sha256",sha256(dimacs).hexdigest(),flush=True)
    hint = [E[ij] if bit=="1" else -E[ij] for ij,bit in zip(E26,W)]
    s = Glucose4(bootstrap_with=F,with_proof=True)
    s.set_phases(hint)
    clock = time.monotonic()
    timer = Timer(222,s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        ans = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("unrestricted result",ans,"seconds",round(time.monotonic()-clock,2),
          s.accum_stats(),flush=True)
    if ans is True:
        model = set(s.get_model())
        bits = "".join("1" if v in model else "0" for v in E.values())
        print("lex 1=red",bits)
        result = counts(bits,27)
        print("direct counts red / 80730, blue / 888030:",result,flush=True)
        assert result == (0,0)
        s.delete()
        return
    if getattr(s,"prfile",None) is not None:
        fd = os.dup(s.prfile.fileno())
        s.delete()
        with os.fdopen(fd,"rb") as pf, (here/"trace.drat").open("wb") as out:
            pf.seek(0)
            shutil.copyfileobj(pf,out)
    else:
        pr = s.get_proof()
        with (here/"trace.drat").open("w") as out:
            for line in pr:
                print(line,file=out)
        s.delete()
    path = here/"trace.drat"
    with path.open("rb") as f:
        first = f.read(70)
        f.seek(max(0,path.stat().st_size-100))
        last = f.read()
    print("trace bytes",path.stat().st_size,"first",first,"tail",last,flush=True)
    if ans is False and shutil.which("drat-trim"):
        import subprocess
        try:
            q = subprocess.run(["drat-trim",str(here/"base.cnf"),str(path)],
                               capture_output=True,timeout=55)
            print("independent checker",q.returncode,q.stdout[-400:],q.stderr[-200:])
        except subprocess.TimeoutExpired:
            print("independent checker needs another run")
if __name__ == "__main__":
    run()
'''
script = work/"experiment.py"
script.write_text(src)
exec(compile(src,str(script),"exec"),{"__file__":str(script),"__name__":"__main__"})
```
