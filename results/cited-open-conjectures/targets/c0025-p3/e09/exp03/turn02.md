```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from shutil import which
import importlib.metadata as md
import sys

# Compute the actual Monster classes in the 23-section. For fixed 23-part
# x, conjugacy is conjugacy inside C_M(x), not inside N_M(<x>).
S = list(permutations(range(4)))
one = tuple(range(4))
def mul(a, b):
    return tuple(a[i] for i in b)
def shape(a):
    pending = set(one)
    cycles = []
    while pending:
        i = min(pending)
        n = 0
        while i in pending:
            pending.remove(i)
            i = a[i]
            n += 1
        cycles.append(n)
    return tuple(sorted(cycles))

threes = [t for t in S if shape(t) == (1, 3)]
rows = {}
for g in S:
    s = shape(g)
    c = 23 * sum(mul(g, h) == mul(h, g) for h in S)
    centralizes = any(mul(g, t) == mul(t, g) for t in threes)
    inverts = any(mul(g, t) == mul(mul(t, t), g) for t in threes)
    status = "centralizer" if centralizes else "inversion only" if inverts else "miss"
    row = (c, status)
    assert rows.setdefault(s, row) == row

# Fi24' contains a Sylow 23-subgroup of M. Hence x centralizes a 3A;
# conjugacy of the four C3's in the S4 factor makes all four eligible.
tally = Counter()
for s, (c, status) in sorted(rows.items()):
    tally[status] += F(2, c)  # one class for each of the two 23-part classes
    print("23-part=23A or 23B; S4 shape=", s, "|C_M|=", c, status, "mass=", F(2, c))
assert sum(tally.values()) == F(2, 23)
print("23-section masses:", dict(tally))

# Check the cubic-root criterion for BOTH order-23 classes directly.
# In C23 x S4, write the desired x as (1,id) in additive coordinates.
for exponent in (1, -1):
    roots = [(a, t) for a in range(23) for t in threes if 3*a % 23 == exponent % 23]
    assert len(roots) == 8
    assert all(23*a % 23 == 0 and 23 % 3 == 2 for a, t in roots)
    print("order-69 roots cubing to x^%s:" % exponent, len(roots),
          "(23rd power is the inverse 3A generator)")
absent = {19:1, 31:2, 41:1, 47:2, 59:2, 71:2}
bound = sum(F(k,p) for p,k in absent.items()) + tally["miss"]
print("exact certified lower bound", bound, "margin", bound-F(89,325))

# Look for a table-only installation, bundled CAS, or packaged CTblLib
# archive without using the network or inspecting other users' directories.
print("relevant installed distributions:",
      sorted(d.metadata["Name"] for d in md.distributions()
             if any(k in (d.metadata["Name"] or "").lower()
                    for k in ("sage", "libgap", "ctbllib", "moonshine", "mmgroup", "juliacall"))))
print("public CAS executables:",
      {k: which(k) for k in ("gap", "gap.sh", "sage", "julia", "magma") if which(k)})
cwd = Path.cwd()
paths = set()
if cwd != Path("/") and cwd != Path.home():
    for pat in ("cto*.tbl*", "*[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*",
                "*[Ff]i24*", "*[Mm]onster*.json*", "*[Mm]onster*.csv*"):
        paths.update(cwd.rglob(pat))
for base in {Path("/usr"), Path("/usr/local"), Path("/opt"), Path(sys.prefix), Path("/opt/homebrew")}:
    for pat in ("share/gap*/pkg/*/tbl/cto*.tbl*", "lib/gap*/pkg/*/tbl/cto*.tbl*",
                "lib/*/gap*/gap", "gap*/pkg/*/tbl/cto*.tbl*",
                "sage*/local/share/gap*/pkg/*/tbl/cto*.tbl*",
                "share/sagemath/gap*/pkg/*/tbl/cto*.tbl*",
                "Cellar/gap/*/libexec/pkg/*/tbl/cto*.tbl*"):
        paths.update(base.glob(pat))
paths.update(Path("/var/cache/apt/archives").glob("gap-character-tables*.deb"))
print("candidate data directories (one matching filename per directory):",
      {str(p.parent): p.name for p in sorted(paths)})
```
