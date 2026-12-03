```python
from fractions import Fraction
from pathlib import Path
from importlib import metadata
import re
import shutil
import subprocess
import sys

# ATLAS maximal subgroup 29:14 of Fi24'.  Its Sylow 29-subgroup
# is characteristic, so its normalizer contains this maximal subgroup
# and cannot be all of the simple group.  Thus it IS the normalizer.
G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
H = G // 306936
p = 29
nP, rem = divmod(G, p*14)
assert rem == 0 and nP % p == 1 and H % p != 0
# The complement acts faithfully, so C_G(P)=P.  In particular there
# are no additional elements of composite order divisible by 29.
sizes = [G//p] * ((p-1)//14)
assert sum(sizes) == nP*(p-1)
print("29A,29B: centralizers 29,29; sizes", sizes)
print("Exact number and proportion of 29-divisible derangements:",
      sum(sizes), Fraction(sum(sizes), G))
print("Remaining comparison: other zero classes must contribute at least",
      Fraction(89,325)-Fraction(sum(sizes),G), "to rule out this action.")

# Look for alternate *public math datasets* rather than assume that
# having no GAP executable means that no machine-readable input exists.
# Do not inspect home directories, other workspaces, or network sources.
def mathpkg(name):
    return re.search(r"gap|sage|atlasrep|ctbl|chevie|sporadic|monster|"
                     r"moonshine|lmfdb|groupnames|magma|oscar|nemo|"
                     r"symmetrica|meataxe|pari[-_]|lieart|smallgrp|"
                     r"group[-_]?theory|character[-_]?table", name, re.I)

print("Workspace math files:",
      [str(p) for p in Path.cwd().glob("*")
       if mathpkg(p.name) or p.suffix.lower() in
       {".tbl",".g",".g3",".gap",".m",".mtx",".perm",".json",".csv",".npz"}][:40])
print("Alternative math distributions:",
      sorted(n for d in metadata.distributions()
             if (n := d.metadata.get("Name","")) and mathpkg(n)))
if shutil.which("dpkg-query"):
    s = subprocess.run(["dpkg-query","-W","-f=${db:Status-Abbrev} ${Package}\n"],
                       capture_output=True,text=True,timeout=15,check=True)
    pkgs = [x[3:].strip() for x in s.stdout.splitlines()
            if x.startswith("ii") and mathpkg(x[3:])]
    print("System math-data packages:", pkgs)
    for name in pkgs:
        s = subprocess.run(["dpkg-query","-L",name],capture_output=True,
                           text=True,timeout=10,check=True)
        hits = [x for x in s.stdout.splitlines()
                if re.search(r"fi2[34]|fischer|ctosp|ctof|ctbllib.*/(?:data|tbl)/",
                             x,re.I)]
        if hits:
            print(name, hits[:30])

for root in (Path("/opt"), Path("/usr/share/julia"), Path("/usr/share/R"),
             Path("/usr/local/share/julia"), Path("/usr/local/lib/R/site-library"),
             Path("/opt/conda/pkgs"), Path("/var/cache/apt/archives"),
             Path("/usr/share/common-lisp/source")):
    if root.is_dir():
        candidates = sorted(p.name for p in root.iterdir() if mathpkg(p.name))
        if candidates:
            print("Public package resources:", root, candidates)
```

