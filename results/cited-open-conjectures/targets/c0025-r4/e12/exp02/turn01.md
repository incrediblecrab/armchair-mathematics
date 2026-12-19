```python
from pathlib import Path
from shutil import which
import subprocess
import sys

gap_code = r'''
if LoadPackage("ctbllib") = fail then
  Print("NO_CTBL\n");
  QUIT_GAP(1);
fi;
for name in ["ON", "Ly", "Th"] do
  t := CharacterTable(name);;
  n := Size(t);;
  o := OrdersClassRepresentatives(t);;
  c := SizesCentralizers(t);;
  s := SizesConjugacyClasses(t);;
  lab := ClassNames(t);;
  idx := [1..Length(o)];;
  if Sum(s) <> n or not ForAll(idx, i -> s[i]*c[i] = n) then
    Error("inconsistent class sizes");
  fi;
  Print("\nTABLE ", name, " order=", n, "\n");
  for i in idx do Print(lab[i], ":", c[i], " "); od;
  Print("\n");
  for p in Set(FactorsInt(n)) do
    cols := Filtered(idx, i -> o[i] = p);;
    j := cols[1];;
    powers := Set([1..p-1], a -> PowerMap(t,a)[j]);;
    if powers = cols then
      miss := Filtered(idx, i -> c[i] mod p <> 0);;
      d := Sum(s{miss});;
      Print("RETAIN ", p, " t=",lab[j], " degree=",s[j],
            " D=",d," delta=", d/n," margin=",325*d-89*n,
            " missed=",lab{miss},"\n");
    else
      Print("SKIP ",p," orbit=",lab{powers}," all=",lab{cols},"\n");
    fi;
  od;
od;
QUIT_GAP(0);
'''

gap = which("gap") or which("gap.sh")
sage = which("sage")
if gap or sage:
    cmd = [gap] if gap else [sage, "-gap"]
    res = subprocess.run(cmd + ["-q", "-T", "-x", "4096"], input=gap_code,
                         text=True, capture_output=True, timeout=220)
    print(res.stdout)
    if res.stderr:
        print(res.stderr[:2500])
    if res.returncode:
        print("GAP exit:", res.returncode)
else:
    print("No GAP or Sage executable on PATH.")

roots = [Path.cwd(), Path(sys.prefix) / "share/gap", Path("/usr/share/gap"),
         Path("/usr/local/share/gap"), Path("/opt/homebrew/share/gap")]
for root in dict.fromkeys(roots):
    if root.is_dir():
        matches = sorted({str(p) for pattern in
                          ("**/ctosp*.tbl*", "**/ctomaxi*.tbl*", "**/ctprimar.tbl*",
                           "**/ctbllib*/PackageInfo.g", "**/ctbllib*.tar*")
                          for p in root.glob(pattern)})
        if matches:
            print("Local character table resources:", matches)
cache = Path("/var/cache/apt/archives")
if cache.is_dir():
    print("Cached CTblLib packages:", list(cache.glob("gap-character-tables*.deb")))
```
