```python
from math import prod
from pathlib import Path
from shutil import which
import subprocess

G = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
H = 2**16 * prod(2**d - 1 for d in (2, 4, 6, 8))
print("|F4(2)|, |Sp8(2)|, coset degree:", G, H, G // H)
print("A violation requires D <=", (89 * G - 1) // 325)

gap = which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = fail then
    Print("CTblLib unavailable\n"); QUIT_GAP(1);
fi;
g := CharacterTable("F4(2)");;
h := CharacterTable("S8(2)");;
if g = fail or h = fail then Print("Missing table\n"); QUIT_GAP(1); fi;
Print("Tables: ", Identifier(h), " -> ", Identifier(g), "\n");
s := SizesConjugacyClasses(g);;
names := ClassNames(g);;
missing := f -> Difference([1..Length(s)], Set(f));;
report := function(m)
    local d;
    d := Sum(s{m});
    Print("Missing classes: ", names{m}, "\nClass sizes: ", s{m},
          "\nD = ", d, "; delta = ", d/Size(g),
          "; 325D - 89|G| = ", 325*d-89*Size(g), "\n");
end;;
stored := GetFusionMap(h,g);;
if stored <> fail then Print("Stored fusion:\n"); report(missing(stored)); fi;
fs := PossibleClassFusions(h,g);;
ms := Set(List(fs,missing));;
Print("Admissible maps: ",Length(fs),"; distinct missing sets: ",Length(ms),"\n");
for m in ms do report(m); od;
QUIT_GAP(0);
'''
    try:
        p = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=250)
        print(p.stdout, "GAP exit:", p.returncode)
    except subprocess.TimeoutExpired as e:
        print("Fusion search timed out; partial output:", e.stdout)
else:
    print("GAP not on PATH. Sage:", which("sage"), "Magma:", which("magma"))
    for base in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
                 Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/sagemath/gap/pkg")):
        if base.is_dir():
            print("Relevant local data:", base,
                  sorted(p.name for p in base.iterdir()
                         if any(k in p.name.lower() for k in ("ctbl", "atlas", "f4", "gap"))))
```
