```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from threading import Timer
import hashlib, shutil, subprocess, time

work = Path(mkdtemp(prefix="palt4-cmon9-"))
print("Artifact directory:", work, flush=True)

source = r'''
from itertools import combinations
from pysat.formula import CNF

n = 25
V = range(n)
edges = list(combinations(V, 2))
D = {}
for t in (1, 2, 4):
    for i, j in edges:
        if j-i >= t:
            D[t,i,j] = len(D)+1
B = {(i,j): D[1,i,j] for i,j in edges}

def formula():
    f = CNF()
    for i,j,k,l in combinations(V, 4):
        f.append([B[i,l], B[j,k], B[j,l]])
        f.append([B[i,l], B[j,k], B[i,k]])
    for t in (1,2):
        for i,h,j in combinations(V, 3):
            if min(h-i,j-h) >= t:
                f.append([-D[t,i,h], -D[t,h,j], D[2*t,i,j]])
    for i,h,j in combinations(V, 3):
        if min(h-i,j-h) >= 4:
            f.append([-B[i,j], -D[4,i,h], -D[4,h,j]])
    return f

def seed_blue(i,j):
    return j-i > 2 and (i,j) != (0,24)

def seed_phases():
    reach = {(1,i,j): seed_blue(i,j) for i,j in edges}
    for t in (2,4):
        for i,j in edges:
            if j-i >= t:
                reach[t,i,j] = any(reach[t//2,i,h] and reach[t//2,h,j]
                                   for h in range(i+t//2,j-t//2+1))
    return [v if reach[key] else -v for key,v in D.items()]

def audit(red):
    red = set(red)
    assert red <= set(edges)
    blue = [[True]*n for _ in V]
    for i,j in red:
        blue[i][j] = blue[j][i] = False
    r1 = r2 = c9 = four = nine = 0
    for i,j,k,l in combinations(V,4):
        four += 1
        r1 += not (blue[i][l] or blue[l][j] or blue[j][k])
        r2 += not (blue[l][i] or blue[i][k] or blue[k][j])
    for s in combinations(V,9):
        nine += 1
        if blue[s[0]][s[-1]] and all(blue[x][y] for x,y in zip(s,s[1:])):
            c9 += 1
    assert (four,nine) == (12650,2042975)
    return dict(red_edges=len(red), four_sets=four, red_0312=r1,
                red_3021=r2, nine_sets=nine, blue_perimeters=c9)
'''
(work/"instance.py").write_text(source)
exec(compile(source, str(work/"instance.py"), "exec"))
from pysat.solvers import Glucose4

f = formula()
cnf = work/"unrestricted.cnf"
f.to_file(str(cnf))
print("CNF:", f.nv, "variables,", len(f.clauses), "clauses; SHA256",
      hashlib.sha256(cnf.read_bytes()).hexdigest())
print("Phase seed only:", audit([e for e in edges if not seed_blue(*e)]), flush=True)

with Glucose4(bootstrap_with=f.clauses, with_proof=True) as solver:
    solver.set_phases(seed_phases())
    solver.conf_budget(180000)
    timer = Timer(140, solver.interrupt)
    start = time.monotonic()
    timer.start()
    try:
        result = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("Unrestricted result:", result, "seconds:", round(time.monotonic()-start,2),
          "statistics:", solver.accum_stats(), flush=True)
    if result is True:
        model = set(solver.get_model())
        red = [e for e in edges if -B[e] in model]
        assert all((B[e] in model) != (-B[e] in model) for e in edges)
        counts = audit(red)
        print("Red edges (all others blue):", red)
        print("Independent enumeration:", counts)
        assert not any(counts[k] for k in ("red_0312","red_3021","blue_perimeters"))
        (work/"witness.txt").write_text(repr(red)+"\n"+repr(counts)+"\n")
    elif result is False:
        proof = work/"unrestricted.drat"
        with proof.open("w") as out:
            for line in solver.get_proof():
                print(line, file=out)
        print("Proof retained:", proof, "bytes:", proof.stat().st_size, flush=True)
        checker = shutil.which("drat-trim")
        if checker:
            check = subprocess.run([checker,str(cnf),str(proof)], capture_output=True,
                                   timeout=100)
            print("Independent checker:", check.returncode,
                  check.stdout[-1500:].decode(errors="replace"))
        else:
            print("Proof not yet independently checked.")
    else:
        print("Budget exhausted; no conclusion. Proof checker available:",
              shutil.which("drat-trim"))
```
