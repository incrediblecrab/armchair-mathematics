```python
from fractions import Fraction as F
from pathlib import Path
from importlib.metadata import distributions
from shutil import which
import sys
import sysconfig

# Check for offline data distributions and archives, not just GAP executables.
for d in distributions():
    name = d.metadata.get("Name", "").lower()
    files = [str(x) for x in (d.files or ()) if any(
        k in str(x).lower() for k in
        ("ctbllib", "ctomonst", "ctobmon", "ctospora", "moonshine",
         "monster_group", "atlasofgroups"))]
    if files or name in {"clifford", "galois", "cypari2", "juliacall", "python-flint"}:
        print("distribution", name, d.version, files[:16])
print("public math tools", {k: which(k) for k in ("julia", "Singular", "gp", "macaulay2", "math")})
for p in Path(".").iterdir():
    if not p.name.startswith("."):
        print("workspace resource", p.name)
roots = {Path(sys.prefix)/"share", Path(sysconfig.get_path("data"))/"share",
         Path("/usr/share"), Path("/usr/local/share"), Path("/opt")}
for root in sorted(roots):
    if root.is_dir():
        matches = [p for p in root.iterdir()
                   if any(k in p.name.lower() for k in
                          ("gap", "sage", "julia", "atlasrep", "ctbllib", "monster"))]
        print("public math data", str(root), [p.name for p in matches])
        for p in matches:
            if p.is_dir():
                print("table files", [str(x) for pat in ("**/cto*.tbl*", "**/ctbllib*.tar*")
                                      for x in p.glob(pat)][:25])

# Independent partial certificate from Sylow counting. For p occurring
# just once in |G|, the mass of all p-singular elements is k_p/p, where
# k_p is the number of ambient order-p classes: C_G(P)=P x O_{p'}(C_G(P)).
# Pick primes absent in the stabilizer, with pairwise products exceeding
# the ambient maximum element order (70 in B, 119 in M).
# Multiplicities below are LOWER bounds: use only the indicated ATLAS
# split prime classes; all other listed primes need just Cauchy's theorem.
rows = [
    ("B", "2A", 70, {23:1, 31:2, 47:2}),
    ("B", "2B", 70, {13:1, 17:1, 19:1, 31:2, 47:2}),
    ("M", "2A", 119, {29:1, 41:1, 59:2, 71:2}),
    ("M", "2B", 119, {17:1, 19:1, 29:1, 31:1, 41:1, 47:1, 59:2, 71:2}),
]
from itertools import combinations
for g, t, maxord, kp in rows:
    assert all(p*q > maxord for p,q in combinations(kp,2))
    b = sum(F(k,p) for p,k in kp.items())
    print(g,t,"p-singular lower bound",b,"margin over target",b-F(89,325),
          "excludes" if b >= F(89,325) else "unresolved")
```
