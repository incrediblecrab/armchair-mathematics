```python
from pathlib import Path
import hashlib, subprocess, sys, zipfile

work = Path("/tmp/palt4-cmon9-a3tqvave")
checker = work / "verify.py"
checker.write_text(r'''
from collections import Counter
from hashlib import sha256
from itertools import combinations, pairwise
from pathlib import Path
from pysat.formula import CNF
from pysat.solvers import Minisat22

base = Path(__file__).resolve().parent
cnf = base / "unrestricted.cnf"
proof = base / "unrestricted.drat"
rup = base / "checked.rup"
assert sha256(cnf.read_bytes()).hexdigest() == "a1cc5813cf32bdfa6e667f8c6cde2001e2005560af8b90bc0cf38d4f8e859cf9"
f = CNF(from_file=str(cnf))

# Reconstruct the expected clause multiset without importing the generator.
V = range(25)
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
assert f.nv == len(keys) == 807
assert Counter(tuple(sorted(c)) for c in f.clauses) == expected
print("Independent reconstruction matches all", sum(expected.values()), "clauses.", flush=True)

# Check additions by reverse unit propagation, not a second SAT search.
# Drop deletion records in the retained RUP proof: keeping previously
# verified clauses cannot invalidate a unit-propagation conflict.
added = deleted = 0
root_conflict = empty_seen = False
with Minisat22(bootstrap_with=f.clauses) as up, rup.open("w") as out:
    def verify(clause, line):
        global added, root_conflict, empty_seen
        if not root_conflict:
            consistent, _ = up.propagate(assumptions=[-x for x in clause])
            if consistent:
                raise ValueError(f"Not RUP at proof line {line}: {clause}")
            root_conflict = not up.add_clause(clause, no_return=False)
        print(*clause, 0, file=out)
        added += 1
        empty_seen |= not clause

    with proof.open() as inp:
        for line, text in enumerate(inp,1):
            words = text.split()
            if not words or words[0] == "c":
                continue
            deletion = words[0] == "d"
            nums = list(map(int, words[int(deletion):]))
            assert nums and nums[-1] == 0 and all(0 < abs(x) <= f.nv for x in nums[:-1])
            if deletion:
                deleted += 1
            else:
                verify(nums[:-1], line)
    implicit_empty = not empty_seen
    if implicit_empty:
        verify([], "explicit final closure")
assert empty_seen and root_conflict
print("VERIFIED UNSAT:", added, "RUP additions including empty;",
      deleted, "deletions omitted; appended final empty:", implicit_empty)
for path in (proof,rup):
    print(path.name, path.stat().st_size, "bytes; SHA256", sha256(path.read_bytes()).hexdigest())

# Audit the matching lower-bound certificate: eight consecutive red triples.
r1 = r2 = c9 = four = nine = 0
def red(x,y):
    return x//3 == y//3
for i,j,k,l in combinations(range(24),4):
    four += 1
    r1 += red(i,l) and red(l,j) and red(j,k)
    r2 += red(l,i) and red(i,k) and red(k,j)
for s in combinations(range(24),9):
    nine += 1
    c9 += not red(s[0],s[-1]) and all(not red(x,y) for x,y in pairwise(s))
assert (four,nine,r1,r2,c9) == (10626,1307504,0,0,0)
print("K24 lower certificate: four-sets, nine-sets, red 0312, red 3021, blue C9:",
      four,nine,r1,r2,c9)
''')
subprocess.run([sys.executable, str(checker)], check=True, timeout=240)
archive = work / "certificate.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED) as z:
    for name in ("instance.py", "unrestricted.cnf", "unrestricted.drat", "checked.rup", "verify.py"):
        z.write(work/name, arcname=name)
print("Certificate archive:", archive, "SHA256", hashlib.sha256(archive.read_bytes()).hexdigest())
```
