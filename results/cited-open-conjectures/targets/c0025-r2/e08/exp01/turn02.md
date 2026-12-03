```python
from pathlib import Path
from fractions import Fraction
import os, re, gzip

# Look for installed public table data even if the GAP interpreter is absent.
roots = [Path.cwd(), Path("/usr/share"), Path("/usr/lib"), Path("/usr/local"),
         Path("/opt"), Path("/var/cache/apt/archives")]
table = re.compile(r"^(?:cto.*(?:spor|atlas).*|ct(?:list|primar))\.tbl(?:\.gz)?$", re.I)
archive = re.compile(r"^(?:gap-character-tables|ctbllib|gap[-_]packages).*"
                     r"(?:\.deb|\.tar\.(?:gz|xz|bz2)|\.zip)$", re.I)
hits = []
for root in roots:
    if not root.is_dir():
        continue
    for parent, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if d not in
                   {".git", "node_modules", "__pycache__", "proc", "home"}]
        for f in files:
            if table.match(f) or archive.match(f):
                hits.append(Path(parent) / f)
print("Local CTblLib files:", [str(p) for p in hits])
for p in hits:
    if table.match(p.name):
        opener = gzip.open if p.suffix == ".gz" else open
        with opener(p, "rt", encoding="latin1") as fh:
            data = fh.read()
        for g in ("ON", "Ly", "Th"):
            m = re.search(r'(?:MOT|ALN|ARC)\s*\(\s*"' + g + r'"\s*,', data, re.I)
            if m:
                print(p.name, g, data[m.start():m.start()+1600])

# An independent partial check using the ATLAS Sylow normalizers.
# For p || |G|, the mass of *all* elements of order divisible by p is
# (p-1)/(p*[N_G(P):C_G(P)]): C_G(P) splits as P times its p'-complement.
# Here the selected Sylow groups are self-centralizing, so these masses
# consist just of elements of order p and are pairwise disjoint.
for g, stabilizer_primes, normalizers in [
    ("ON", {2,3,5,7}, [(11,10), (19,6), (31,15)]),
    ("Ly", {2,3,5,7,11}, [(31,6), (37,18), (67,22)])]:
    assert all(p not in stabilizer_primes for p, _ in normalizers)
    mass = sum(Fraction(p-1, p*e) for p,e in normalizers)
    print(g, "selected prime classes", [(p,(p-1)//e) for p,e in normalizers],
          "partial mass", mass, "partial mass minus target", mass-Fraction(89,325))
```
