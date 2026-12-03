```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec
import gzip
import re
import sys

gap = which("gap")
sage = which("sage")
program = r'''
if LoadPackage("ctbllib") = fail then QUIT_GAP(2); fi;
for id in ["Th", "Ly"] do
    t := CharacterTable(id);;
    o := OrdersClassRepresentatives(t);;
    c := SizesCentralizers(t);;
    s := SizesConjugacyClasses(t);;
    names := ClassNames(t);;
    n := Size(t);;
    ix := [1..Length(o)];;
    inv := Filtered(ix, i -> o[i] = 2);;
    if Length(inv) <> 1 then Error("involutions are not transitive"); fi;
    if Sum(s) <> n or not ForAll(ix, i -> c[i]*s[i] = n) then
        Error("class equation failed");
    fi;
    missed := Filtered(ix, i -> c[i] mod 2 = 1);;
    sq := PowerMap(t, 2);;
    hitOdd := Set(List(Filtered(ix, i -> o[i] mod 4 = 2), i -> sq[i]));;
    if missed <> Filtered(ix, i -> o[i] mod 2 = 1 and not (i in hitOdd)) then
        Error("independent square-map check failed");
    fi;
    d := Sum(s{missed});;
    Print(id, " order=", n, " involution=", names[inv[1]],
          " degree=", s[inv[1]], " totalClasses=", Length(ix), "\n");
    for i in missed do
        Print("  ", names[i], " centralizer=", c[i], " classSize=", s[i], "\n");
    od;
    Print("D=", d, " delta=", d/n, " 325D-89|G|=", 325*d-89*n, "\n");
od;
Print("BOTH_CHECKED\n");
QUIT_GAP(0);
'''
cmd = [gap, "-q", "-b"] if gap else ([sage, "-gap", "-q", "-b"] if sage else None)
if cmd:
    proc = run(cmd, input=program, text=True, capture_output=True, timeout=100)
    print(proc.stdout, end="")
    if "BOTH_CHECKED" in proc.stdout and proc.returncode == 0:
        sys.exit(0)
    print("GAP exit:", proc.returncode, proc.stderr[:1500])

# A GAP installation is not needed if the ordinary table files are present.
roots = [Path.cwd(), Path(sys.prefix) / "share/gap", Path("/usr/share/gap"),
         Path("/usr/local/share/gap"), Path("/opt/homebrew/share/gap")]
tables = set()
for root in roots:
    if root.is_dir():
        tables.update(root.glob("**/ctbo*.tbl*"))
for p in sorted(tables):
    if not p.is_file():
        continue
    text = (gzip.open(p, "rt", encoding="latin1") if p.suffix == ".gz"
            else p.open(encoding="latin1"))
    with text:
        data = text.read()
    for group in ("Th", "Ly"):
        m = re.search(r'MOT\s*\(\s*"' + group + r'"\s*,', data, re.I)
        if m:
            print("TABLE", group, p, data[m.start():m.start()+1300])
if not tables:
    print("No ordinary GAP table files found in workspace or standard GAP data roots.")
print("Available interfaces:", {k: bool(find_spec(k)) for k in ("sage", "libgap", "gappy")})
print("Cached CTblLib packages:", [p.name for p in Path("/var/cache/apt/archives").glob("*ctbl*")])
```
