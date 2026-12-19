```python
from pathlib import Path
from fractions import Fraction
from importlib.util import find_spec
from shutil import which
import subprocess
import sys

gap = which("gap") or which("gap.sh")
sage = which("sage")
if gap or sage:
    program = r'''
SizeScreen([240, 40]);;
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  certify := function(t, omitted, action, degree)
    local c, names, d, n;
    c := SizesCentralizers(t);
    names := ClassNames(t);
    if Sum(c, x -> 1/x) <> 1 then Error("class masses do not sum to one"); fi;
    n := Sum(omitted, i -> Size(t)/c[i]);
    d := n/Size(t);
    Print(action, " degree=", degree, " derangements=", n, "/", Size(t), "\n");
    Print("classes=", List(omitted, i -> [names[i], c[i]]), "\n");
    Print("delta=", d, "  325A-89B=", 325*NumeratorRat(d)-89*DenominatorRat(d), "\n");
  end;;
  t := CharacterTable("Th");;
  if t <> fail then
    inv := Positions(OrdersClassRepresentatives(t), 2);;
    if Length(inv) <> 1 then Error("expected one involution class"); fi;
    certify(t, Filtered([1..NrConjugacyClasses(t)], i -> IsOddInt(SizesCentralizers(t)[i])),
            "Th on involutions", SizesConjugacyClasses(t)[inv[1]]);
  fi;
  g := CharacterTable("Co1");;
  if g <> fail then
    for name in ["Co3", "Co2", "2^11:M24"] do
      h := CharacterTable(name);
      if h = fail then
        Print("missing stabilizer table: ",name,"; maximal subgroup names: ",Maxes(g),"\n");
      else
        f := GetFusionMap(h,g);
        if f = fail then
          Print("missing stored fusion: ",Identifier(h)," -> Co1\n");
        else
          cc := SizesCentralizers(g);;
          hc := SizesCentralizers(h);;
          if Length(f) <> Length(hc) or
             OrdersClassRepresentatives(g){f} <> OrdersClassRepresentatives(h)
             then Error("incompatible fusion"); fi;
          fixed := List(cc, x -> 0);;
          for j in [1..Length(f)] do fixed[f[j]] := fixed[f[j]] + cc[f[j]]/hc[j]; od;
          if not ForAll(fixed, x -> IsInt(x) and x >= 0) or
             Sum([1..Length(cc)], i -> fixed[i]/cc[i]) <> 1 or
             fixed[1] <> Size(g)/Size(h) then Error("invalid fixed-point counts"); fi;
          certify(g, Positions(fixed,0), Concatenation("Co1/",name), fixed[1]);
        fi;
      fi;
    od;
  fi;
fi;
QUIT;
'''
    cmd = [gap, "-q", "-b", "-T"] if gap else [sage, "-gap", "-q", "-b", "-T"]
    p = subprocess.run(cmd, input=program, text=True, capture_output=True, timeout=160)
    print(p.stdout, p.stderr, "exit:", p.returncode)
else:
    print("No GAP or Sage executable")

print("Available math modules:", [s for s in ("sage", "libgap", "gappy", "mmgroup", "cypari2")
                                  if find_spec(s) is not None])
roots = [Path.cwd(), Path(sys.prefix)/"share", Path("/usr/share"), Path("/usr/local/share"),
         Path("/opt/homebrew/share"), Path("/usr/share/sagemath"), Path("/usr/local/lib")]
patterns = ("ctbllib*", "gap/pkg/[Cc][Tt]bl[Ll]ib*", "gap*/pkg/ctbllib*",
            "gap*/pkg/atlasrep*", "GAP.jl", "mmgroup", "cto*.tbl*", "Co1*.json",
            "Th.json", "gap-character-tables*.deb")
hits = {p for root in roots for pattern in patterns for p in root.glob(pattern)}
print("Local table sources:", sorted(map(str, hits)))
subtotal = sum((Fraction(1, c) for c in (13, 19, 31, 31, 21)), Fraction())
print("Th subtotal from supplied data:", subtotal, "remaining gap:", Fraction(89, 325)-subtotal)
```
