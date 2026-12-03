```python
from fractions import Fraction
from math import prod
from pathlib import Path
from shutil import which
import subprocess
import sys

G = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
H = 2**16 * prod(2**d - 1 for d in (2, 4, 6, 8))
assert G == 69888 * H
print("|G|, |H|, index, threshold D:", G, H, G // H, Fraction(89*G, 325))

gap = which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = true then
  h := CharacterTable("S8(2)");; g := CharacterTable("F4(2)");;
  fus := GetFusionMap(h,g);;
  if fus <> fail then
    hit := Set(fus);; m := Difference([1..NrConjugacyClasses(g)],hit);;
    z := SizesConjugacyClasses(g);; d := Sum(z{m});;
    Print("index=",Size(g)/Size(h)," hit=",Length(hit)," missed=",Length(m),"\n");
    Print("missed [index,name,size]=",List(m,i->[i,ClassNames(g)[i],z[i]]),"\n");
    Print("D=",d," delta=",d/Size(g)," signed=",325*d-89*Size(g),"\n");
  else Print("No stored fusion returned\n"); fi;
fi;
QUIT;
'''
    p = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    print(p.stdout)

print("Available computational tools:", {s: which(s) for s in ("gap", "sage", "g++", "clang++")})
roots = [Path.cwd(), Path(sys.prefix)/"share/gap/pkg", Path("/usr/share/gap/pkg"),
         Path("/usr/local/share/gap/pkg"), Path("/opt/homebrew/share/gap/pkg")]
for root in dict.fromkeys(roots):
    if root.is_dir():
        matches = sorted({str(p) for pat in ("ctbllib*", "CTblLib*", "*f4*tbl*", "*ctbllib*.deb")
                          for p in root.glob(pat)})
        print("Local character-table resources:", root, matches)
```
