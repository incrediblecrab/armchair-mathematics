```python
from pathlib import Path
from importlib.metadata import distributions
from importlib.util import find_spec
from shutil import which
import ctypes.util
import sys

print("Math executables:", {n: which(n) for n in
      ("gap", "gap.sh", "sage", "magma", "julia", "WolframKernel", "gp")})
print("GAP library:", ctypes.util.find_library("gap"))
print("Python interfaces:", {n: bool(find_spec(n)) for n in
      ("libgap", "sage", "gappy", "cypari2", "mmgroup")})

def relevant(name):
    s = name.lower()
    return any(k in s for k in ("ctbllib", "ctblpope", "ctosp", "atlasrep",
                                "atlasofgroup", "sporadic", "moonshine",
                                "thompsongroup", "lyonsgroup"))

for dist in distributions():
    hits = [str(f) for f in (dist.files or ()) if relevant(f.name)]
    if hits:
        print("Installed data:", dist.metadata["Name"], hits[:40])

roots = [Path(p) for p in ("/usr/share", "/usr/local/share", "/opt",
                            "/Applications", "/opt/homebrew/Cellar",
                            "/usr/local/Cellar", "/var/cache/apt/archives")]
roots.append(Path(sys.prefix) / "share")
for root in sorted(set(roots)):
    if root.is_dir():
        matches = [p for p in root.iterdir()
                   if relevant(p.name) or p.name.lower().startswith(
                       ("gap", "sagemath", "sage-", "magma", "mathematica", "oscar"))]
        if matches:
            print("Public math packages:", [str(p) for p in matches])

cwd = Path.cwd()
print("Workspace math data:", [str(p.relative_to(cwd)) for p in cwd.rglob("*")
      if relevant(p.name) or p.name.lower() in ("ly.json", "th.json", "ly.tbl", "th.tbl")][:80])

# Even without a table, identify the prime orders for which every element
# provably deranges: none can occur in an involution stabilizer.
from math import factorial
from sympy import factorint
for name, G, H in [
    ("Ly", 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67, factorial(11)),
    ("Th", 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31,
     2**9 * factorial(9)//2)
]:
    assert G % H == 0
    print(name, "degree", G//H, "primes absent from involution stabilizer",
          sorted(set(factorint(G)) - set(factorint(H))))
```
