```python
from fractions import Fraction
from pathlib import Path
from shutil import which
import subprocess

gap = which("gap") or next((str(p) for p in map(Path, (
    "/opt/homebrew/bin/gap", "/usr/local/bin/gap", "/usr/bin/gap"
)) if p.is_file()), None)

if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  for gn in ["J3","He","Ru","HN","J4"] do
    t := CharacterTable(gn);;
    ms := Maxes(t);;
    sz := SizesConjugacyClasses(t);;
    cn := ClassNames(t);;
    ord := OrdersClassRepresentatives(t);;
    Print("GROUP ",gn," order=",Size(t)," maxes=",ms,"\n");
    for i in [1..Length(ms)] do
      h := CharacterTable(ms[i]);;
      if h = fail then
        Print(i," ",ms[i]," missing subgroup table\n");
      else
        f := GetFusionMap(h,t);;
        if f <> fail then
          hit := Set(f);;
          tag := "stored fusion";
        else
          hit := Filtered([1..Length(sz)],
              j -> ord[j] in OrdersClassRepresentatives(h));;
          tag := "order lower bound";
        fi;
        z := Difference([1..Length(sz)],hit);;
        d := Sum(sz{z});;
        Print(i," ",ms[i]," index=",Size(t)/Size(h)," ",tag,
              " D=",d," mass=",d/Size(t));
        if 325*d <= 89*Size(t) then Print(" zeros=",cn{z}); fi;
        Print("\n");
      fi;
    od;
  od;
fi;
QUIT;
'''
    r = subprocess.run([gap, "-q", "-b", "-T", "-x", "1000"], input=program,
                       text=True, capture_output=True, timeout=220)
    print(r.stdout, r.stderr, "exit", r.returncode)
else:
    roots = [Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/sagemath/gap/pkg"),
             Path.cwd()]
    print("GAP not on PATH; local table resources:",
          [str(p) for r in roots if r.is_dir()
           for pattern in ("ctbllib*", "CTblLib*", "tomlib*", "*.tbl", "*.tbl.gz")
           for p in r.glob(pattern)])

# Independent exclusion that needs no character-table software.
# ATLAS J3: N(P17)=17:8 and N(P19)=19:9, both Frobenius.
# For p exactly dividing |G|, the mass of elements of order divisible by p
# is (p-1)/(p*[N(P):C(P)]), hence at least 1/p.
G = 50_232_960
assert G == 2**7 * 3**5 * 5 * 17 * 19
m17, m19 = Fraction(16, 17*8), Fraction(18, 19*9)
for name, mass in [
    ("J3 / (17:8): orders divisible by 5 or 19", Fraction(1,5) + m19),
    ("J3 / (3^(2+1+2):8): orders divisible by 5, 17 or 19",
     Fraction(1,5) + m17 + m19),
]:
    # The sets are disjoint since C(P17)=P17 and C(P19)=P19.
    Dmin = G * mass
    assert Dmin.denominator == 1
    print(name, "D >=", Dmin, "delta >=", mass,
          "325*Dmin - 89*|G| =", 325*Dmin - 89*G)
```
