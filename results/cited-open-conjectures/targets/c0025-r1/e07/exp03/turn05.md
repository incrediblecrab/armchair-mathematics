```python
from fractions import Fraction as R
from collections import Counter
from math import gcd
from pathlib import Path
import gzip
import re
import sys

H = 495766656000
degree = 8386560
G = degree * H
# (cyclic subgroup order, normalizer order in Co3, fixed nonsingular vectors)
rows = [
    (1,H,degree),(2,190080,2048),(2,2903040,30720),
    (3,9072,120),(3,58320,2016),(3,699840,36),
    (4,3072,512),(4,46080,512),(5,1200,120),(5,6000,10),
    (6,144,8),(6,216,32),(6,432,96),(6,2592,12),(6,8640,36),
    (7,252,28),(8,128,32),(8,768,32),(8,768,32),(9,486,6),(9,972,3),
    (10,80,8),(10,240,10),(11,110,6),(12,144,8),(12,192,8),(12,576,8),
    (14,84,4),(15,120,6),(15,240,1),(18,108,3),(20,80,2),(21,252,1),
    (22,110,2),(23,253,1),(24,192,2),(24,192,2),(30,240,1)
]
hist = Counter()
for n,N,F in rows:
    assert H % N == 0
    phi = sum(gcd(i,n)==1 for i in range(1,n+1))
    hist[F] += H//N * phi
assert sum(hist.values()) == H
# Double count (g, fixed point) for each positive fixed-point count separately.
ambient = {}
for F,h in hist.items():
    ambient[F], rem = divmod(degree*h,F)
    assert rem == 0
ambient[0] = G - sum(ambient.values())
assert ambient[degree] == 1 and sum(F*a for F,a in ambient.items()) == G
rank, rem = divmod(sum(F**2*a for F,a in ambient.items()), G)
assert rem == 0
delta = R(ambient[0],G)
print("Co3 histogram (F, number of stabilizer elements):",sorted(hist.items()))
print("Co1 order:",G,"derangements:",ambient[0],"rank:",rank)
print("delta:",delta,"excess:",delta-R(89,325))
print("Order-23 fixed-point count: 1; ambient mass:",
      sum(R(sum(gcd(i,n)==1 for i in range(1,n+1)),N*F)
          for n,N,F in rows if n==23))
five = [(11,110,6),(14,84,4),(15,120,6),(20,80,2),(22,110,2)]
lower = sum(R(sum(gcd(i,n)==1 for i in range(1,n+1)),N)*(1-R(1,F))
            for n,N,F in five)
print("Five-packet lower bound:",lower,"excess:",lower-R(89,325))

# A standalone CTblLib data installation can exist without a GAP executable.
# Check only the workspace and conventional public package directories.
roots = [Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
         Path(sys.prefix)/"share/gap", Path("/usr/share/sagemath"),
         Path("/opt/sage/local/share/gap"), Path("/opt/homebrew/share/gap")]
files = set()
for root in roots:
    if root.is_dir():
        for pat in ("ct*.tbl*", "tbl/ct*.tbl*", "*[Tt]bl*/tbl/ct*.tbl*",
                    "pkg/*[Tt]bl*/tbl/ct*.tbl*", "gap*/pkg/*[Tt]bl*/tbl/ct*.tbl*"):
            files.update(root.glob(pat))
fusion = central = None
intlist = r"\[\s*(\d+(?:\s*,\s*\d+)*)\s*\]"
for file in sorted(files):
    if not file.name.endswith((".tbl",".tbl.gz")):
        continue
    text = (gzip.open(file,"rt",encoding="latin1").read() if file.suffix==".gz"
            else file.read_text(encoding="latin1"))
    f = re.search(r'ALF\s*\(\s*"Co3"\s*,\s*"Co1"\s*,\s*'+intlist,text,re.I)
    if f:
        fusion = list(map(int,f[1].split(",")))
    m = re.search(r'MOT\s*\(\s*"Co1"\s*,',text,re.I)
    if m:
        body = text[m.end():].split(");",1)[0]
        for s in re.finditer(intlist, body):
            vals = list(map(int,s[1].split(",")))
            if vals[0]==G and sum(R(1,c) for c in vals)==1:
                central=vals
                break
if central and fusion:
    missed=[(i,c) for i,c in enumerate(central,1) if i not in fusion]
    assert sum(R(1,c) for i,c in missed)==delta
    print("Missed ambient CTblLib class positions and centralizers:",missed)
else:
    print("No ambient fusion/centralizer pair recovered from",len(files),
          "local table files; the stabilizer histogram is the exact certificate.")
```
