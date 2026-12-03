```python
from pathlib import Path
from tempfile import mkdtemp
import shutil
import importlib.util
import subprocess
import sys

out = Path(mkdtemp(prefix="mc4-ap7-dp-"))
program = out / "search.py"
program.write_text(r'''
from itertools import combinations, pairwise
from pathlib import Path
from time import monotonic
import hashlib
import sys
from pysat.solvers import Cadical195

out = Path(__file__).parent
V = range(1, 22)
edges = list(combinations(V, 2))
x = {e: n for n, e in enumerate(edges, 1)}  # positive = blue
seed = {e for e in edges if e[1]-e[0] <= 6}
phase = [n if e in seed else -n for e, n in x.items()]
clauses = []

def new(prefer):
    n = len(phase) + 1
    phase.append(n if prefer else -n)
    return n

def neg(x):
    return not x if type(x) is bool else -x

def add(*lits):
    if any(v is True for v in lits):
        return
    clauses.append([v for v in lits if v is not False])

# Common red neighbours of i and j cannot occur both inside and
# outside (i,j): the two neighbours would complete a monotone cycle.
for i, j in edges:
    if j == i+1 or (i,j) == (1,21):
        continue
    inside = new(any((i,z) not in seed and (z,j) not in seed
                     for z in range(i+1, j)))
    for z in V:
        if z != i and z != j:
            add(x[tuple(sorted((i,z)))], x[tuple(sorted((z,j)))],
                inside if i < z < j else -inside)
for a,b,c,d in combinations(V, 4):
    add(x[a,b], x[b,c], x[c,d], x[a,d])

# For even t, D[t,i,j] means a blue inward alternating walk of t
# edges starts at i in [i,j]; for odd t it starts at j in [i,j].
# The next vertex either skips the opposite endpoint, or uses it
# and leaves a walk of length t-1 on the remaining interval.
D = {}
for t in range(1, 7):
    for span in range(t, 21):
        for i in range(1, 22-span):
            j = i + span
            if t % 2:
                p = D.get((t,i+1,j), False)
                h = D.get((t-1,i,j-1), t == 1)
            else:
                p = D.get((t,i,j-1), False)
                h = D[t-1,i+1,j]
            b = x[i,j]
            if t == 6:
                add(-b, neg(h))
                continue
            def preferred(lit):
                return lit if type(lit) is bool else phase[lit-1] > 0
            y = D[t,i,j] = new(preferred(p) or (preferred(b) and preferred(h)))
            add(neg(p), y)
            add(-b, neg(h), y)
            add(-y, p, b)
            add(-y, p, h)

def counts(red):
    def tally(n, walk, red_wanted):
        return sum(all((tuple(sorted((s[u],s[v]))) in red) == red_wanted
                       for u,v in pairwise(walk))
                   for s in combinations(V, n))
    return tally(4,(0,1,2,3,0),True), tally(7,(0,6,1,5,2,4,3),False)

assert counts(set(edges)-seed) == (0,15)
# Check every auxiliary seed phase: the only failures should be
# the 15 final AP constraints, one for each possible outer edge.
assert sum(not any(phase[abs(v)-1] == v for v in c) for c in clauses) == 15
cnf = out / "compact.cnf"
cnf.write_text(f"p cnf {len(phase)} {len(clauses)}\n" +
               "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
print("compact variables, clauses, sha256:", len(phase), len(clauses),
      hashlib.sha256(cnf.read_bytes()).hexdigest(), flush=True)

if __name__ == "__main__":
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        s.set_phases(phase)
        start = monotonic()
        result = None
        while result is None and monotonic()-start < 215:
            s.conf_budget(30000)
            result = s.solve_limited()
        print("SAT result:", result, "statistics:", s.accum_stats(), flush=True)
        if result is True:
            model = set(s.get_model())
            red = {e for e,n in x.items() if -n in model}
            cert = counts(red)
            assert cert == (0,0)
            print("red edges (complement blue):", sorted(red), "counts:", cert)
            print("seed changes blue->red, red->blue:", len(red & seed),
                  len((set(edges)-seed)-red))
        elif result is False:
            # Preserve the native proof stream without expanding it into RAM.
            import shutil
            pr = s.prfile
            pr.flush()
            pr.seek(0)
            dest = out / "compact.drat"
            with dest.open("wb") as f:
                shutil.copyfileobj(pr, f)
            print("proof:", dest, "bytes:", dest.stat().st_size, flush=True)
            checker = shutil.which("drat-trim")
            if checker:
                import subprocess
                c = subprocess.run([checker,str(cnf),str(dest)], capture_output=True,
                                   timeout=35)
                print("checker:", c.returncode, c.stdout[-800:], c.stderr[-300:])
''')
print("artifact directory:", out, "checkers:",
      {c: shutil.which(c) for c in ("drat-trim","lrat-check","cadical","kissat")},
      flush=True)
try:
    proc = subprocess.run([sys.executable, str(program)], timeout=272)
    print("search exit:", proc.returncode)
except subprocess.TimeoutExpired:
    print("Search reached wall-clock limit; no conclusion.")
```
