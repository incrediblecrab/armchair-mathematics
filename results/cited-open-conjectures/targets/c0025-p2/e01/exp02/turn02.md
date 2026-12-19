```python
from pathlib import Path
from importlib.metadata import distributions
from shutil import which
from math import prod, gcd
from sympy import factorint
import sys

# Check for local table files or packaged copies even if GAP is not on PATH.
# Outside the task directory, restrict lookup to software/data installations.
keys = ("ctbl", "ctoa", "gap-", "libgap", "sagemath", "atlasrep",
        "fi22", "fi23", "fi24", "fischer", "primgrp", "sporadic")
def relevant(name):
    s = name.lower()
    return s in ("gap", "sage", "atlasofgroups") or any(k in s for k in keys)

hits = set()
for p in Path.cwd().rglob("*"):
    if relevant(p.name):
        hits.add(str(p))
for dist in distributions():
    for f in dist.files or ():
        if any(relevant(part) for part in f.parts):
            hits.add(str(dist.locate_file(f)))
for base in {Path(sys.prefix), Path("/usr"), Path("/usr/local"),
             Path("/opt"), Path("/opt/homebrew")}:
    for folder in ("", "bin", "share", "lib", "lib64", "libexec", "share/doc",
                   "lib/x86_64-linux-gnu", "Cellar"):
        directory = base / folder
        if directory.is_dir():
            for child in directory.iterdir():
                if relevant(child.name):
                    hits.add(str(child))
cache = Path("/var/cache/apt/archives")
if cache.is_dir():
    hits.update(str(p) for p in cache.glob("*.deb") if relevant(p.name))
print("Matching local software/data paths:", len(hits))
for p in sorted(hits)[:100]:
    print(p)
print("Other algebra runtimes:", {n: which(n) for n in ("magma", "julia", "libgap", "gap.sh")})

# Independent exact index checks; a prime dividing |G| but not |H|
# proves every G-class with order divisible by that prime is omitted.
u = 2**15 * prod(2**i - (-1)**i for i in range(2, 7)) // gcd(6, 3)
f22 = 2**17 * 3**9 * 5**2 * 7 * 11 * 13
f23 = 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23
f24 = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
for g, h, n, G, H in (("Fi22", "2.U6(2)", 3510, f22, 2*u),
                       ("Fi23", "2.Fi22", 31671, f23, 2*f22),
                       ("Fi24'", "Fi23", 306936, f24, f23)):
    assert n * H == G
    print(g, h, "degree", n, "|G|", G, "|H|", H,
          "primes absent from H", sorted(set(factorint(G)) - set(factorint(H))),
          "largest D giving a counterexample", (89*G-1)//325)
```
