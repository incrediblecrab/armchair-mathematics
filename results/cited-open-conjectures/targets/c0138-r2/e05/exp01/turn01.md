```python
from pathlib import Path
from math import gcd, prod
from fractions import Fraction
from importlib.util import find_spec
from shutil import which
import os, sys
import sympy as S

# For z=4x the rational 2-torsion coordinates are roots of a monic integer cubic.
def gap_triple(model):
    a1, a2, a3, a4, a6 = model
    b2, b4, b6 = a1*a1 + 4*a2, a1*a3 + 2*a4, a3*a3 + 4*a6
    z = S.Symbol("z")
    roots = sorted(S.Poly(z**3 + b2*z**2 + 8*b4*z + 16*b6, z).ground_roots())
    if len(roots) != 3:
        return None
    assert all(r.is_Integer for r in roots)
    u, v, w = map(int, roots)
    h = gcd(v-u, w-v)
    a, b = sorted(((v-u)//h, (w-v)//h))
    return a, b, a+b

def presentations(a, b, c):
    F = {n: S.factorint(n) for n in (a, b, c)}
    N = prod(set().union(*F.values()))
    if b*b <= N**3:
        return
    for T, U in ((b, c), (c, b)):
        e = gcd(*F[T].values())
        for s in range(4, e+1):
            if e % s:
                continue
            p = prod(l**(v//s) for l, v in F[T].items())
            q = prod(l**(v//s) for l, v in F[U].items())
            k = U // q**s
            assert p**s == T and k*q**s == U and gcd(p, k*q) == 1
            if k == 1 or q == 1:
                continue
            P = a*p*k*q
            yield tuple(map(int, (s, p, q, k, N, P, b*b, P**3)))

a, b = 2, 109*9**5
control = gap_triple((0, b-a, 0, -a*b, 0))
assert control == (a, b, 23**5)
[row] = presentations(*control)
s, p, q, k, N, P, lhs, rhs = row
assert (s, p, q, k, N, P) == (5, 23, 9, 109, 15042, 45126)
assert N**3 < lhs < rhs
assert (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s  # Legendre
print("CONTROL triple, (s,p,q,k), N^3, b^2, P^3, R:",
      control, row[:4], N**3, lhs, rhs, Fraction(lhs, rhs))

# Locate task data offline, including standard public PARI and Sage dataset locations.
prefixes = ("allcurves", "allbsd", "allgens", "curvedata", "ec_curvedata",
            "ecdata", "cremona", "ellcurves", "ell0.", "pari-elldata")
def relevant(name):
    t = name.lower()
    return t.startswith(prefixes) or t in ("elldata", "ell0", "ecdata", "ec_nfcurves")

found = set()
cwd = Path.cwd()
if cwd not in (Path(cwd.anchor), Path.home()):
    for base, dirs, names in os.walk(cwd, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and d not in ("node_modules", "__pycache__")]
        for n in dirs + names:
            if relevant(n):
                found.add(str(Path(base)/n))
else:
    found.update(str(f) for f in cwd.iterdir() if relevant(f.name))

for share in {Path("/usr/share"), Path("/usr/local/share"), Path(sys.prefix)/"share",
              Path("/opt/sage/local/share"), Path("/opt/homebrew/share")}:
    for rel in ("pari/elldata", "pari/ell", "cremona", "sagemath/cremona",
                "sagemath/ellcurves", "ellcurves", "ecdata"):
        f = share/rel
        if f.exists():
            found.add(str(f))
            if f.is_dir():
                found.update(str(g) for g in f.iterdir() if relevant(g.name))
found.update(str(f) for f in Path("/var/cache/apt/archives").glob("pari-elldata*.deb"))
print("DATA matches:", len(found))
for f in sorted(found)[:50]:
    print(f)
print("TOOLS:", {t: which(t) for t in ("gp", "sage", "mwrank", "MagMath", "sqlite3")})
print("MODULES:", {t: find_spec(t) is not None for t in ("cypari2", "sage", "lmfdb", "flint")})
```
