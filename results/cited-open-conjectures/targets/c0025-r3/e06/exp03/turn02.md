```python
from fractions import Fraction
from importlib import metadata
from pathlib import Path
import math
import shutil
import sys

# Look specifically for installed mathematical data, including CTblLib's
# cto*.tbl files, which need not have "Fi24" anywhere in their filenames.
def relevant(name):
    s = str(name).lower()
    base = s.rsplit("/", 1)[-1]
    return (any(k in s for k in ("ctbllib", "fi24", "fi23", "ctospora",
                                 "ctofisc", "fischer24", "fischer23"))
            or (base.startswith("cto") and ".tbl" in base))

for d in metadata.distributions():
    fs = [str(f) for f in (d.files or ()) if relevant(f)]
    if fs:
        print("Installed package data:", d.metadata["Name"],
              [(str(d.locate_file(f))) for f in fs[:12]])

roots = {Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
         Path(sys.prefix) / "share/gap", Path("/usr/share/sagemath"),
         Path("/usr/local/lib/gap"), Path("/usr/lib/gap")}
for base in map(Path, ("/opt", "/usr/local/share", "/usr/share", "/opt/homebrew/Cellar")):
    if base.is_dir():
        for pat in ("[gG][aA][pP]*", "[sS]age*", "[oO][sS][cC][aA][rR]*",
                    "[mM]agma*", "[cC][tT][bB][lL]*", "[aA]tlas[rR]ep*"):
            roots.update(base.glob(pat))
for root in sorted(roots):
    if not root.is_dir():
        continue
    hits = [p for p in root.rglob("*") if relevant(p.name) and p.is_file()]
    if hits:
        print("Table resources:", root, [str(p) for p in hits[:30]])
for exe in ("gap", "gap.sh", "gap3", "magma", "wolframscript", "math", "Singular"):
    if shutil.which(exe):
        print("Executable:", exe, shutil.which(exe))

# A table-independent exact subcount: if |G|_29 = 29 and P is Sylow,
# C_G(P) = P x K with |K| prime to 29. Each element of 29-divisible
# order belongs to exactly one such centralizer with nontrivial P-part.
# Hence the total proportion of these derangements is 28/(29*[N:C]).
G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
H = 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23
assert G == 306936 * H and math.gcd(H, 29) == 1
q, rem = divmod(G, 29)
assert rem == 0 and q % 29 != 0
print("|Fi24'|, |Fi23|, index:", G, H, G//H)
print("|G|/29 modulo 29 (Sylow constraint on |N(P)|/29):", q % 29)
print("29-divisible derangement mass by possible [N:C]:",
      [(e, str(Fraction(28, 29*e))) for e in range(1,29) if 28 % e == 0])
print("If the ATLAS Sylow normalizer is 29:14, this gives",
      Fraction(2,29), "and leaves", Fraction(89,325)-Fraction(2,29),
      "to reach the threshold; this is not the full delta.")
```
