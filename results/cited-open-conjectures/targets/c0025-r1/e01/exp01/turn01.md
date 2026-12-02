```python
from pathlib import Path
from importlib.util import find_spec
import shutil
import subprocess
import sys

gap = shutil.which("gap")
sage = shutil.which("sage")
print("GAP:", gap, "Sage:", sage)
print("Python interfaces:", [m for m in ("libgap", "sage", "gappy", "pynauty", "igraph") if find_spec(m)])

if gap:
    program = r'''
if LoadPackage("ctbllib") <> true then
  Print("CTblLib unavailable\n"); QUIT_GAP(1);
fi;
SizeScreen([4096, 24]);;
Print("CTblLib ", PackageInfo("ctbllib")[1].Version, "\n");
sweep := function(gn, hn)
  local g, h, ids, id, t, f, maps, recf, z, c, sz, n, d, names, hc, hits, i, fixed;
  g := CharacterTable(gn);
  h := CharacterTable(hn);
  if g = fail or h = fail then Print("Missing table: ", gn, "/", hn, "\n"); return; fi;
  ids := [hn];
  if HasMaxes(g) then
    for id in Maxes(g) do
      t := CharacterTable(id);
      if t <> fail and Size(t) = Size(h) then AddSet(ids, id); fi;
    od;
  fi;
  Print("\nTARGET ", gn, "/", hn, " matching stabilizer tables ", ids, "\n");
  c := SizesCentralizers(g); sz := SizesConjugacyClasses(g); n := Size(g);
  names := ClassNames(g);
  for id in ids do
    t := CharacterTable(id);
    f := GetFusionMap(t, g);
    maps := [];
    if f <> fail then AddSet(maps, f); fi;
    for recf in ComputedClassFusions(t) do
      if recf.name = Identifier(g) then AddSet(maps, recf.map); fi;
    od;
    if IsEmpty(maps) then Print("No stored fusion for ", id, "\n"); fi;
    for f in maps do
      if not ForAll(f, IsInt) then Print("Ambiguous fusion: ", id, "\n"); continue; fi;
      hc := SizesConjugacyClasses(t);
      hits := List(c, x -> 0);
      for i in [1..Length(hc)] do hits[f[i]] := hits[f[i]] + hc[i]; od;
      fixed := List([1..Length(c)], i -> c[i]*hits[i]/Size(t));
      z := Filtered([1..Length(c)], i -> fixed[i] = 0);
      d := Sum(sz{z});
      if not ForAll(fixed, IsInt) or fixed[1] <> n/Size(t)
         or Sum([1..Length(c)], i -> sz[i]*fixed[i]) <> n
         or d <> Sum(z, i -> n/c[i]) then Error("Inconsistent fusion"); fi;
      Print("source=", id, " degree=", fixed[1], " |G|=", n,
            " D=", d, " delta=", d/n, " margin=", 325*d-89*n,
            "\nmissed (label,centralizer)=", List(z, i -> [names[i], c[i]]), "\n");
    od;
  od;
end;;
for p in [["HS","M22"],["McL","M22"],["Co3","M23"],["Co2","M23"],
          ["Fi22","2.U6(2)"],["Fi23","2.Fi22"],["Fi24'","Fi23"]] do
  sweep(p[1],p[2]);
od;
QUIT_GAP(0);
'''
    r = subprocess.run([gap, "-q", "-b"], input=program, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=220)
    print(r.stdout)
else:
    roots = [Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/usr/local"),
             Path("/opt"), Path("/opt/homebrew")]
    patterns = ("ctbllib*", "gap/pkg/ctbllib*", "share/gap/pkg/ctbllib*",
                "lib/gap/pkg/ctbllib*", "gap*/pkg/ctbllib*", "atlasrep*",
                "ctoa*.tbl*", "share/gap/pkg/atlasrep*", "gap*/bin/gap",
                "gap", "gap-character-tables*.deb", "ctbllib*.tar*")
    paths = {str(p) for root in roots for pattern in patterns for p in root.glob(pattern)}
    paths.update(str(p) for p in Path("/var/cache/apt/archives").glob("gap-character-tables*.deb"))
    print("Local GAP/data candidates:", sorted(paths))
```
