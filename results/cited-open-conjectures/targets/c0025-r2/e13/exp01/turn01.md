```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
import subprocess
import sys

gap = which("gap")
print("GAP:", gap, flush=True)
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then Error("ctbllib unavailable"); fi;
g := CharacterTable("Fi22");;
h := CharacterTable("O7(3)");;
if Size(g) / Size(h) <> 14080 then Error("wrong subgroup index"); fi;
maps := Filtered(ComputedClassFusions(h), r -> r.name = Identifier(g));;
if Length(maps) = 0 then
    for name in Maxes(g) do
        t := CharacterTable(name);
        if t <> fail and Size(t) = Size(h) then
            cand := Filtered(ComputedClassFusions(t), r -> r.name = Identifier(g));
            if Length(cand) > 0 then h := t; maps := cand; break; fi;
        fi;
    od;
fi;
if Length(maps) = 0 then Error("no stored embedding-specific fusion"); fi;
f := maps[1].map;;
cg := SizesConjugacyClasses(g);;
ch := SizesConjugacyClasses(h);;
hits := List(cg, x -> 0);;
for j in [1..Length(ch)] do hits[f[j]] := hits[f[j]] + ch[j]; od;
pi := List([1..Length(cg)], i -> 14080 * hits[i] / cg[i]);;
weighted := Sum([1..Length(cg)], i -> cg[i]*pi[i]);;
if pi[1] <> 14080 or weighted <> Size(g) or
   not ForAll(pi, x -> IsInt(x) and x >= 0) then Error("invalid coset character"); fi;
z := Positions(pi, 0);;
d := Sum(cg{z});;
Print("tables=", Identifier(h), " -> ", Identifier(g), "\nfusion=", f,
      "\npi=", pi, "\npi(1)=", pi[1], " weighted=", weighted,
      "\nzero classes=", ClassNames(g){z}, "\nzero class sizes=", cg{z},
      "\n|G|=", Size(g), " |H|=", Size(h), " D=", d,
      " delta=", d/Size(g), " 325D-89|G|=", 325*d-89*Size(g), "\n");
QUIT;
'''
    run = subprocess.run([gap, "-q", "-b", "-T"], input=program, text=True,
                         capture_output=True, timeout=100)
    print(run.stdout, run.stderr, flush=True)
    if "325D-89|G|=" in run.stdout:
        sys.exit(0)

for module in ("sage", "libgap", "gappy", "mmgroup"):
    print(module, bool(find_spec(module)))
roots = [Path("/usr/share/gap"), Path("/usr/local/share/gap"),
         Path(sys.prefix) / "share/gap", Path("/opt/homebrew/share/gap")]
for root in roots:
    if root.is_dir():
        print("GAP data:", root,
              [str(p) for p in (root / "pkg").glob("*[Tt][Bb][Ll]*")])
cwd = Path.cwd()
for pat in ("*Fi22*", "*fi22*", "*ctbllib*", "ctprimar.tbl*", "ctfisc*.tbl*",
            "*14080*"):
    print("local", pat, [str(p.relative_to(cwd)) for p in cwd.glob(pat)][:20])
```
