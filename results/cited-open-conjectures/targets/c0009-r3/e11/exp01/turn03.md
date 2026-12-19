```python
from pathlib import Path
from tempfile import mkdtemp
import hashlib, subprocess, sys, zipfile

work = Path(mkdtemp(prefix="p4-c9-certificate-"))
replay = work / "reproduce.py"
replay.write_text(r'''
from collections import Counter
from hashlib import sha256
from itertools import combinations, pairwise
from pathlib import Path
import pysat
from pysat.formula import CNF
from pysat.solvers import Glucose4, Minisat22

base = Path(__file__).resolve().parent
cnf, drat, rup = (base / name for name in ("unrestricted.cnf", "unrestricted.drat", "checked.rup"))
V = range(25)
edges = list(combinations(V, 2))
D = {}
for t in (1, 2, 4):
    for i, j in edges:
        if j-i >= t:
            D[t,i,j] = len(D)+1
B = {(i,j): D[1,i,j] for i,j in edges}

f = CNF()
for i,j,k,l in combinations(V,4):
    f.append([B[i,l], B[j,k], B[j,l]])
    f.append([B[i,l], B[j,k], B[i,k]])
for t in (1,2):
    for i,h,j in combinations(V,3):
        if min(h-i,j-h) >= t:
            f.append([-D[t,i,h], -D[t,h,j], D[2*t,i,j]])
for i,h,j in combinations(V,3):
    if min(h-i,j-h) >= 4:
        f.append([-B[i,j], -D[4,i,h], -D[4,h,j]])
f.to_file(str(cnf))
digest = sha256(cnf.read_bytes()).hexdigest()
assert digest == "a1cc5813cf32bdfa6e667f8c6cde2001e2005560af8b90bc0cf38d4f8e859cf9"
print("python-sat", pysat.__version__, "CNF SHA256", digest, flush=True)

# Reconstruct the expected clauses independently from the rank traversals
# and all legal midpoints of increasing paths with 2, 4 or 8 edges.
g = CNF(from_file=str(cnf))
keys = [(t,i,j) for t in (1,2,4) for i in V for j in range(i+t,25)]
var = {key: k for k,key in enumerate(keys,1)}
expected = Counter()
for s in combinations(V,4):
    for ranks in ((0,3,1,2), (3,0,2,1)):
        path = [s[r] for r in ranks]
        expected[tuple(sorted(var[1,min(x,y),max(x,y)] for x,y in pairwise(path)))] += 1
for length in (2,4,8):
    half = length//2
    for i in V:
        for j in range(i+length,25):
            target = var[length,i,j] if length < 8 else -var[1,i,j]
            for h in range(i+half,j-half+1):
                expected[tuple(sorted((target,-var[half,i,h],-var[half,h,j])))] += 1
assert g.nv == len(keys) == 807
assert Counter(tuple(sorted(c)) for c in g.clauses) == expected
print("Independent reconstruction matched", sum(expected.values()), "clauses.", flush=True)

reach = {(1,i,j): j-i > 2 and (i,j) != (0,24) for i,j in edges}
for t in (2,4):
    for i,j in edges:
        if j-i >= t:
            reach[t,i,j] = any(reach[t//2,i,h] and reach[t//2,h,j]
                               for h in range(i+t//2,j-t//2+1))
with Glucose4(bootstrap_with=f.clauses, with_proof=True) as solver:
    solver.set_phases([v if reach[k] else -v for k,v in D.items()])
    solver.conf_budget(180000)
    result = solver.solve_limited(expect_interrupt=True)
    print("Unrestricted solver result:", result, solver.accum_stats(), flush=True)
    if result is False:
        drat.write_text("\n".join(solver.get_proof())+"\n")
    elif result is True:
        model = set(solver.get_model())
        assert all((v in model) != (-v in model) for v in B.values())
    else:
        raise RuntimeError("Conflict budget exhausted; no conclusion")

def audit(n, red_edges):
    blue = [[True]*n for _ in range(n)]
    for i,j in red_edges:
        blue[i][j] = blue[j][i] = False
    four = nine = p = q = c = 0
    for i,j,k,l in combinations(range(n),4):
        four += 1
        p += not (blue[i][l] or blue[l][j] or blue[j][k])
        q += not (blue[l][i] or blue[i][k] or blue[k][j])
    for s in combinations(range(n),9):
        nine += 1
        c += blue[s[-1]][s[0]] and all(blue[x][y] for x,y in pairwise(s))
    return four,nine,p,q,c

if result is True:
    red = [e for e in edges if -B[e] in model]
    counts = audit(25, red)
    assert counts == (12650,2042975,0,0,0)
    print("K25 counterexample, red edges (all others blue):", red)
    print("Four-sets, nine-sets, red 0312, red 3021, blue C9:", counts)
    (base/"witness.txt").write_text(repr(red)+"\n"+repr(counts)+"\n")
else:
    # MiniSat is used only for unit propagation, never for a SAT search.
    # Omitting deletions is sound for RUP: extra clauses preserve conflicts.
    added = deleted = 0
    root_conflict = saw_empty = False
    with Minisat22(bootstrap_with=g.clauses) as up, drat.open() as inp, rup.open("w") as out:
        def check(clause, line):
            global root_conflict, saw_empty, added
            if not root_conflict:
                consistent, _ = up.propagate(assumptions=[-x for x in clause])
                if consistent:
                    raise ValueError(f"Addition at line {line} is not RUP: {clause}")
                root_conflict = not up.add_clause(clause, no_return=False)
            print(*clause, 0, file=out)
            added += 1
            saw_empty |= not clause

        for line,text in enumerate(inp,1):
            words = text.split()
            if not words or words[0] == "c":
                continue
            deletion = words[0] == "d"
            nums = list(map(int,words[int(deletion):]))
            assert nums and nums[-1] == 0 and all(0 < abs(x) <= g.nv for x in nums[:-1])
            if deletion:
                deleted += 1
            else:
                check(nums[:-1], line)
        if not saw_empty:
            check([], "explicit final closure")
    assert saw_empty and root_conflict
    print("VERIFIED UNSAT:", added, "RUP additions including empty;", deleted, "deletions omitted.")
    for path in (drat,rup):
        print(path.name, path.stat().st_size, "bytes; SHA256", sha256(path.read_bytes()).hexdigest())

    red24 = [(i,j) for i,j in combinations(range(24),2) if i//3 == j//3]
    counts = audit(24, red24)
    assert counts == (10626,1307504,0,0,0)
    print("K24: eight consecutive red triples, all cross edges blue;", len(red24), "red edges.")
    print("Four-sets, nine-sets, red 0312, red 3021, blue C9:", counts)
''')
subprocess.run([sys.executable, str(replay)], check=True, timeout=250)
files = sorted(p for p in work.iterdir() if p.is_file())
archive = work / "certificate.zip"
with zipfile.ZipFile(archive, "w") as z:
    for p in files:
        z.writestr(zipfile.ZipInfo(p.name), p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)
print("Certificate archive:", archive, "SHA256", hashlib.sha256(archive.read_bytes()).hexdigest())
```
