```python
from pathlib import Path
from shutil import which
from math import prod
import subprocess
import sys

G = 2**36 * prod([2**12-1, 2**9+1, 2**8-1, 2**6-1, 2**5+1, 3]) // 3
orders = {
    "F4(2)": 2**24 * prod(2**d-1 for d in (2, 6, 8, 12)),
    "Fi22": 2**17 * 3**9 * 5**2 * 7 * 11 * 13,
    "O10-(2)": 2**20 * 33 * prod(2**d-1 for d in (2, 4, 6, 8)),
}
print("|G| =", G, "degrees =", {h: G//v for h, v in orders.items()}, flush=True)

program = r'''
if LoadPackage("ctbllib") <> true then Error("CTblLib unavailable"); fi;
t := CharacterTable("2E6(2)");;
if t = fail or Size(t) <> @G@ then Error("wrong ambient table"); fi;
s := SizesConjugacyClasses(t);;
labels := ClassNames(t);;
best := Size(t)+1;;
for pair in @PAIRS@ do
  h := CharacterTable(pair[1]);
  if h = fail or Size(h) <> pair[2] then Error("wrong stabilizer table"); fi;
  maps := Filtered(ComputedClassFusions(h), r -> r.name = Identifier(t));
  if IsEmpty(maps) then Error("no stored direct fusion for ",pair[1]); fi;
  for k in [1..Length(maps)] do
    f := maps[k].map;
    if Length(f) <> NrConjugacyClasses(h) or not ForAll(f, IsInt) then
      Error("incomplete or ambiguous fusion");
    fi;
    miss := Difference([1..Length(s)], Set(f));
    d := Sum(s{miss});
    a := List(s, x -> 0);
    sh := SizesConjugacyClasses(h);
    for i in [1..Length(f)] do a[f[i]] := a[f[i]] + sh[i]; od;
    fixed := List([1..Length(s)], j -> Size(t)*a[j]/(Size(h)*s[j]));
    if not ForAll(fixed, IsInt) or fixed[1] <> Size(t)/Size(h)
       or Sum([1..Length(s)], j -> s[j]*fixed[j]) <> Size(t)
       or Filtered([1..Length(s)], j -> fixed[j]=0) <> miss then
      Error("fixed-coset count inconsistent");
    fi;
    Print(Identifier(h)," fusion ",k,": D=",d," delta=",d/Size(t),
          " 325D-89|G|=",325*d-89*Size(t),"\n");
    if d < best then
      best := d; besth := Identifier(h); bestk := k; bestmiss := miss;
    fi;
  od;
od;
Print("Smallest: ",besth," fusion ",bestk,"\n");
for j in bestmiss do Print(j," ",labels[j]," ",s[j],"\n"); od;
QUIT;
'''.replace("@G@", str(G)).replace(
    "@PAIRS@", "[" + ",".join(f'["{h}",{v}]' for h, v in orders.items()) + "]"
)

gap = which("gap")
sage = which("sage")
if gap or sage:
    cmd = [gap] if gap else [sage, "-gap"]
    p = subprocess.run(cmd + ["-q", "-b", "-T"], input=program, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=220)
    print(p.stdout, "exit status:", p.returncode)
else:
    print("No GAP or Sage executable on PATH.")

roots = [Path.cwd(), Path(sys.prefix)/"share", Path("/usr/share"),
         Path("/usr/local/share"), Path("/opt/homebrew/share"), Path("/opt")]
for root in dict.fromkeys(roots):
    if root.is_dir():
        pats = (("**/ctbllib*", "**/ctprimar.tbl*", "**/ct*.tbl.gz", "**/*2e6*")
                if root == Path.cwd() and root != Path("/") else
                ("gap/pkg/ctbllib*", "gap*/pkg/ctbllib*", "ctbllib*",
                 "sagemath/local/share/gap/pkg/ctbllib*", "sage*/bin/gap"))
        hits = sorted({str(p) for pat in pats for p in root.glob(pat)})
        if hits:
            print("Local table resources:", hits[:30])
```
