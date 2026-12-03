```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec

gap = which("gap")
sage = which("sage")
if gap or sage:
    program = r'''
if LoadPackage("ctbllib") = fail then Error("CTblLib unavailable"); fi;
for name in ["Ly", "Th"] do
    t := CharacterTable(name);;
    c := SizesCentralizers(t);;
    o := OrdersClassRepresentatives(t);;
    labels := ClassNames(t);;
    if Number(o, x -> x = 2) <> 1 or Sum(c, x -> 1/x) <> 1 then
        Error("involution or class-equation check failed");
    fi;
    odd := Filtered([1..Length(c)], i -> c[i] mod 2 = 1);;
    d := Sum(odd, i -> 1/c[i]);;
    n := Size(t)/c[Position(o, 2)];;
    Print(name, " order=", Size(t), " degree=", n, "\n");
    Print("odd centralizers: ", List(odd, i -> [labels[i], c[i]]), "\n");
    Print("derangements=", Size(t)*d, " delta=", d,
          " 325a-89b=", 325*NumeratorRat(d)-89*DenominatorRat(d), "\n");
od;
QUIT;
'''
    cmd = [gap] if gap else [sage, "-gap"]
    p = run(cmd + ["-q", "-r", "-b", "-T"], input=program, text=True,
            capture_output=True, timeout=180)
    print(p.stdout, p.stderr, "exit:", p.returncode)
else:
    print("GAP and Sage executables not on PATH")
    print("Python interfaces:", {m: find_spec(m) is not None
                                 for m in ("libgap", "sage", "gappy", "juliacall")})
    roots = [Path("."), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/homebrew/share/gap"), Path("/usr/share/sagemath")]
    patterns = ("**/ctosp*.tbl*", "**/ctbllib*/PackageInfo.g",
                "**/ctbllib*.tar*", "**/[Ll]y.tbl*", "**/[Tt]h.tbl*")
    for root in roots:
        if root.is_dir():
            print("Table data in", root, ":",
                  sorted({str(p) for pat in patterns for p in root.glob(pat)})[:60])
```
