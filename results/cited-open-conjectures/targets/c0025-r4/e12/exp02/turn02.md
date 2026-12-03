```python
from fractions import Fraction
from math import prod
from pathlib import Path
from shutil import which
from ctypes.util import find_library
from importlib.metadata import distributions
import sys

# ATLAS local data: these Sylow r-subgroups have order r and C_G(P)=P.
# Recover the automizer order a independently: a | r-1 and
# |G|/(ra) = 1 mod r, so a is the least positive residue of |G|/r.
groups = {
    "ON": ({2:9, 3:4, 5:1, 7:3, 11:1, 19:1, 31:1}, [11,19,31]),
    "Ly": ({2:8, 3:7, 5:6, 7:1, 11:1, 31:1, 37:1, 67:1}, [31,37,67]),
    "Th": ({2:15, 3:10, 5:3, 7:2, 13:1, 19:1, 31:1}, [31]),
}
for name, (fac, isolated) in groups.items():
    n = prod(p**e for p,e in fac.items())
    print(name, "|G| =", n)
    mass = Fraction()
    for r in isolated:
        a = (n//r) % r
        assert fac[r] == 1 and (r-1)%a == 0 and n%(r*a) == 0
        syl = n//(r*a)
        assert syl%r == 1
        k = (r-1)//a
        hit = ["1A"] + [str(r)+chr(65+i) for i in range(k)]
        D = n-1-(r-1)*syl
        assert D == n-1-k*(n//r)
        print(f" p={r}, N={r}:{a}, degree={n//r}, missed=all except {hit},",
              f"D={D}, delta={Fraction(D,n)}, margin={325*D-89*n}")
        mass += Fraction(k,r)
    print(" all other p: disjoint missed classes give delta >=", mass,
          "and margin >=", 325*(n*mass)-89*n)

# Look only for relevant, publicly installed math software/data, not user directories.
print("Other math executables:", {x:which(x) for x in
      ("magma","julia","Singular","M2","gap3","gappkg","gp") if which(x)})
print("libgap:", find_library("gap"))
print("Related Python distributions:", sorted(
    n for d in distributions() if (n:=d.metadata.get("Name"))
    and any(s in n.lower() for s in ("sage","gap","sporadic","atlasrep","ctbl","moonshine","mmgroup"))))
roots = {Path("/usr/share"), Path("/usr/local/share"), Path(sys.prefix)/"share",
         Path("/usr/lib"), Path("/usr/local/lib"), Path("/opt")}
for root in sorted(roots):
    if not root.is_dir():
        continue
    for pat in ("gap*", "sage*", "*/*/gap", "*/*/pkg/ctbllib*", "julia*/share/julia",
                "*ctbllib*", "doc/gap-character-tables*", "*/site-packages/*ctbl*",
                "*/dist-packages/sage", "Macaulay2/*Atlas*"):
        for path in root.glob(pat):
            print("Math resource:",path)
```
