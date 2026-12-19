```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec

gap = which("gap") or which("gap.sh")
if gap:
    script = r'''
testInvolutions := function(id)
    local t, n, o, c, s, names, inv, missed, d, i;
    t := CharacterTable(id);
    if t = fail then Error("missing character table: ", id); fi;
    n := Size(t);
    o := OrdersClassRepresentatives(t);
    c := SizesCentralizers(t);
    s := SizesConjugacyClasses(t);
    names := ClassNames(t);
    inv := Positions(o, 2);
    if Length(inv) <> 1 then Error("involutions are not one class"); fi;
    if Sum(s) <> n or not ForAll([1..Length(s)], i -> s[i]*c[i] = n)
       then Error("class equation check failed"); fi;
    missed := Filtered([1..Length(c)], i -> c[i] mod 2 = 1);
    d := Sum(s{missed});
    Print(id, " order=", n, " degree=", s[inv[1]], " classes=", Length(c),
          " missed=", Length(missed), "\n");
    for i in missed do
        Print("  ", names[i], " centralizer=", c[i], " size=", s[i], "\n");
    od;
    Print("D=", d, " delta=", d/n, " 325D-89|G|=", 325*d-89*n, "\n");
end;;
if LoadPackage("ctbllib") <> fail then
    for id in ["ON","Ly","Th"] do testInvolutions(id); od;
    Print("TABLE_PASS_COMPLETE\n");
fi;
QUIT;
'''
    p = run([gap, "-q", "-b", "-T", "-x", "4096"], input=script,
            text=True, capture_output=True, timeout=100)
    print(p.stdout, p.stderr, sep="")
    if "TABLE_PASS_COMPLETE" in p.stdout:
        raise SystemExit

print("GAP executable:", gap, "Sage executable:", which("sage"))
print("Python interfaces:", [m for m in ("sage", "libgap", "gappy") if find_spec(m)])
roots = [Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
         Path("/opt/gap"), Path("/opt/homebrew/share/gap")]
for root in roots:
    if root.is_dir():
        hits = sorted({str(p) for pat in ("**/cto*spor*", "**/ctbllib*",
                                          "**/ctprimar.tbl*", "**/ctlist.tbl*")
                       for p in root.glob(pat)})
        print("Local table sources under", root, hits[:40])
```
