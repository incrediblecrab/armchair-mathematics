```python
from fractions import Fraction
from importlib.metadata import distributions
from math import isqrt
from pathlib import Path
from shutil import which
import re
import subprocess

v, k, lam, mu = 306936, 31671, 3510, 3240
assert k * (k - lam - 1) == (v - k - 1) * mu
disc = (lam - mu)**2 + 4*(k - mu)
assert isqrt(disc)**2 == disc
r, s = ((lam - mu + sign*isqrt(disc)) // 2 for sign in (1, -1))
a = Fraction(-k - (v-1)*s, r-s)
b = v-1-a
assert (a, b) == (57477, 249458)
N = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
H = 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23
assert N == v*H
print("eigenvalue, multiplicity:", (r, int(a)), (s, int(b)))
print("|G| =", N, "largest counterexample D =", (89*N-1)//325)
print("D needed beyond |G|/4 to reach threshold =", (89*N+324)//325 - N//4)

# Look for distributed mathematical data even if no GAP executable is on PATH.
sig = re.compile(r"fi24|f24p|fischer24|306936|ctospora|ctofisc|ctbllib|atlasrep|primgrp", re.I)
for dist in distributions():
    hits = [str(f) for f in (dist.files or ()) if sig.search(str(f))]
    if hits:
        print("packaged data:", dist.metadata["Name"], dist.locate_file(hits[0]), hits[:12])

if which("dpkg-query"):
    proc = subprocess.run(["dpkg-query", "-W", "-f=${binary:Package} ${Status}\n"],
                          capture_output=True, text=True, check=True)
    algebra = re.compile(r"^(gap($|[- :])|libgap|sagemath|libgiac|magma|atlasrep|ctbllib|mathlib|singular|pari-gp)")
    print("system algebra packages:", [p for p in proc.stdout.splitlines() if algebra.search(p)])
for cmd in ("Gap", "GAP", "gap.real", "gowin", "gp", "giac", "MathKernel",
            "WolframKernel", "wolframscript", "Singular", "Oscar"):
    if which(cmd):
        print("algebra executable:", cmd, which(cmd))
for base in map(Path, ("/usr/share", "/usr/local/share", "/usr/lib", "/usr/local/lib",
                       "/opt", "/opt/homebrew/opt", "/opt/homebrew/share")):
    if base.is_dir():
        for pkg in base.iterdir():
            if re.match(r"(gap($|[-0-9])|sage(math)?($|[-0-9])|GAP\.app|magma|oscar|wolfram|atlasrep|ctbllib)", pkg.name, re.I):
                print("algebra install:", pkg)
                hits = [str(p) for p in pkg.rglob("*") if sig.search(p.name)]
                print("matching data:", hits[:25])
```
