```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
from math import gcd, prod
import os, re, sys, sysconfig
from sympy import Poly, QQ, symbols, factorint
from fractions import Fraction

# Control: recover Reyssat's gaps after a rational translation and scaling.
x = symbols("x")
A, T = 23**5, 109 * 9**5
roots = [Fraction(4*r + 1, 4) for r in (-T, 0, A-T)]
poly = Poly(prod(x-r for r in roots), x, domain=QQ)
u, v, w = sorted(poly.ground_roots())
ratio = Fraction(v-u) / Fraction(w-v)
a, b = sorted((ratio.numerator, ratio.denominator))
c = a+b
N = prod(factorint(a*b*c))
q = prod(int(l)**(int(e)//5) for l, e in factorint(T).items())
k = T // q**5
P = a*23*k*q
assert (a,b,c,N,q,P) == (2,T,A,15042,9,45126)
print("control (a,b,c,N,q,P,b^2-N^3,b^2-P^3):",
      (a,b,c,N,q,P,b*b-N**3,b*b-P**3))

# Locate offline curve records, including PARI elldata and Sage's Cremona database.
for mod in ("sage", "cypari2", "cypari", "lmfdb", "ecdata"):
    spec = find_spec(mod)
    print("module", mod, spec.origin if spec else None)
print("executables", {n: which(n) for n in ("gp","sage","mwrank")})
bases = [Path.cwd(), Path("/mnt/data"), Path("/data"), Path("/datasets")]
for prefix in {Path(sys.prefix), Path(sys.base_prefix), Path("/usr"),
               Path("/usr/local"), Path("/opt/homebrew")}:
    for name in ("pari", "sagemath", "sage", "cremona", "ecdata"):
        bases.append(prefix/"share"/name)
for key in ("SAGE_SHARE","PARI_DATADIR","CREMONA_HOME","EC_DATA_DIR","ECDATA_DIR"):
    if os.environ.get(key):
        bases.append(Path(os.environ[key]))
for lib in {sysconfig.get_path("purelib"), sysconfig.get_path("platlib")}:
    if lib:
        for name in ("ecdata", "cypari2", "sage_share", "database_cremona_ellcurve",
                     "sage_databases_cremona_ellcurve", "cypari2/pari_share"):
            bases.append(Path(lib)/name)
pat = re.compile(r"cremona|ecdata|elldata|allcurves|allbsd|curvedata|2tors|torsion|ell[2-4]\d\d(?:\D|$)|ellcurv|\.db$|\.sqlite3?$|\.tar(?:\.\w+)?$|\.zip$", re.I)
seen, matches = set(), []
for base in bases:
    if not base.is_dir() or base.resolve() in seen or base.resolve() == Path("/"):
        continue
    seen.add(base.resolve())
    print("scan", base)
    for folder, dirs, files in os.walk(base, followlinks=False):
        dirs[:] = [d for d in dirs if d not in (".git","node_modules","__pycache__",".venv")]
        for f in files:
            path = Path(folder)/f
            if pat.search(f) or any(t in folder.lower() for t in ("/elldata","/allcurves","/curvedata")):
                matches.append(str(path))
print("matching files", len(matches))
for path in sorted(matches)[:55]:
    print(path)
if len(matches) > 55:
    print("last:", *sorted(matches)[-5:], sep="\n")
```
