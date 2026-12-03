```python
from pathlib import Path
from itertools import permutations
from fractions import Fraction
from shutil import which
from importlib.util import find_spec
import subprocess
import sys

# Rebuild the orientation check without assuming GAP or any stored marks.
# Integers 0,...,7 encode the vectors of F_2^3, with addition given by XOR.
G = []
for a, b, c in permutations(range(1, 8), 3):
    p = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
    if len(set(p)) == 8:
        G.append(p)
n = len(G)
idx = {p: i for i, p in enumerate(G)}
e = idx[tuple(range(8))]
mul = [[idx[tuple(p[v] for v in q)] for q in G] for p in G]
inv = [row.index(e) for row in mul]
conj = [[mul[mul[g][h]][inv[g]] for h in range(n)] for g in range(n)]

def generate(gens):
    H = {e}
    todo = [e]
    for h in todo:
        for s in gens:
            k = mul[h][s]
            if k not in H:
                H.add(k)
                todo.append(k)
    return frozenset(H)

triv = frozenset([e])
queue = [(triv, ())]
orbits = {triv: {triv}}
known = {triv}
for H, gens in queue:
    for s in range(n):
        if s in H:
            continue
        L = generate(gens + (s,))
        if L not in known:
            orb = {frozenset(row[k] for k in L) for row in conj}
            known.update(orb)
            orbits[L] = orb
            queue.append((L, gens + (s,)))

reps = sorted(orbits, key=len)
M = [[(n // (len(H) * len(orbits[H]))) * sum(K <= J for J in orbits[H])
      for K in reps] for H in reps]
x = []
for i, row in enumerate(M):
    assert not any(row[i+1:])
    v, r = divmod(n - sum(m * t for m, t in zip(row, x)), row[i])
    assert r == 0 and v >= 0
    x.append(v)
assert sum(x) == n == 168
maxima = [i for i in range(len(reps)-1)
          if not any(row[i] for row in M[i+1:-1])]
Hpt = frozenset(i for i, p in enumerate(G) if p[1] == 1)
ipt, = (i for i, H in enumerate(reps) if Hpt in orbits[H])
for i in maxima:
    omitted = [(len(K), x[j]) for j, K in enumerate(reps) if x[j] and not M[i][j]]
    D = sum(t for _, t in omitted)
    print("PSL3(2): index", M[i][0], "omitted (cyclic order, count)", omitted,
          "D", D, "delta", Fraction(D, n))
    if i == ipt:
        assert M[i][0] == 7 and D == sum(all(p[v] != v for v in range(1, 8)) for p in G) == 48
assert ipt in maxima
print("Orientation verified;", len(reps), "subgroup classes;", len(known), "subgroups.")

# Locate the offline library, checking only task-local or package-installation paths.
print("Executables:", {s: which(s) for s in ("gap", "gap.sh", "sage")})
print("Python bindings:", {s: find_spec(s) is not None for s in ("libgap", "sage", "gappy")})
roots = {Path.cwd(), Path(sys.prefix) / "share/gap/pkg", Path("/usr/share/gap/pkg"),
         Path("/usr/local/share/gap/pkg"), Path("/opt/homebrew/share/gap/pkg"),
         Path("/var/cache/apt/archives")}
for base in sorted(roots):
    if base.is_dir():
        matches = sorted({p for pattern in ("*[Tt][Oo][Mm][Ll][Ii][Bb]*", "gap-*", "*.tom", "*.tom.gz")
                          for p in base.glob(pattern)})
        for p in matches:
            print("Local data:", p, sorted(f.name for f in p.iterdir())[:18] if p.is_dir() else p.stat().st_size)
gap = which("gap") or which("gap.sh")
if gap or which("sage"):
    cmd = [gap] if gap else [which("sage"), "-gap"]
    probe = '''if LoadPackage("tomlib") <> fail then
Print("TomLib version: ", PackageInfo("tomlib")[1].Version,"\\n");
Print("Catalogue functions: ",Filtered(NamesGVars(),n->PositionSublist(LowercaseString(n),"libtom")<>fail),"\\n");
if IsBoundGlobal("AllLibTomNames") then Print("Catalogue: ",AllLibTomNames(),"\\n"); fi;
fi;
QUIT;
'''
    result = subprocess.run(cmd + ["-q", "-r", "-b"], input=probe, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    print(result.stdout)
```
