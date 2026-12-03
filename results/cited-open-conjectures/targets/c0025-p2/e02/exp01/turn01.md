```python
from pathlib import Path
from math import prod
from shutil import which
from importlib.util import find_spec
import subprocess

g = 2**24 * prod(2**i - 1 for i in (2, 6, 8, 12))
h = 2**16 * prod(2**i - 1 for i in (2, 4, 6, 8))
assert g == 69888 * h
print("|G|, |H|, index:", g, h, g // h)

program = r'''
testFusion := function()
  local G,H,cs,hs,f,fs,omitted,ds,m,fp,i,j,d,sets;
  if LoadPackage("ctbllib") = fail then Print("CTblLib unavailable\n"); return; fi;
  G := CharacterTable("F4(2)"); H := CharacterTable("S8(2)");
  if G = fail or H = fail then Print("ordinary table unavailable\n"); return; fi;
  if Size(G) <> 69888 * Size(H) then Error("wrong tables"); fi;
  cs := SizesCentralizers(G); hs := SizesCentralizers(H);
  f := GetFusionMap(H,G);
  if f = fail then
    fs := PossibleClassFusions(H,G);
    if fs = fail or Length(fs) = 0 then Print("no fusions established\n"); return; fi;
    Print("possible fusions: ",Length(fs),"\n");
  else
    fs := [f]; Print("stored fusion\n");
  fi;
  sets := []; ds := [];
  for m in fs do
    if Length(m) <> Length(hs) or not ForAll(m,IsInt) then
      Error("incomplete fusion");
    fi;
    fp := List(cs,x->0);
    for j in [1..Length(hs)] do
      i := m[j]; fp[i] := fp[i] + cs[i]/hs[j];
    od;
    if fp[1] <> 69888 or not ForAll(fp,IsInt)
       or Sum([1..Length(cs)],i->fp[i]/cs[i]) <> 1 then
      Error("invalid coset character");
    fi;
    omitted := Difference([1..Length(cs)],Set(m));
    if omitted <> Filtered([1..Length(cs)],i->fp[i]=0) then Error("support mismatch"); fi;
    d := Sum(omitted,i->1/cs[i]);
    AddSet(ds,d); AddSet(sets,omitted);
  od;
  Print("distinct proportions: ",ds,"\n");
  if Length(ds) = 1 then
    omitted := sets[1]; d := ds[1];
    Print("distinct omitted sets: ",Length(sets),"; one certificate (position, centralizer): ",
          List(omitted,i->[i,cs[i]]),"\n");
    Print("derangements: ",Size(G)*d,"; d: ",d,"; 325d-89: ",325*d-89,"\n");
  fi;
end;;
testFusion(); QUIT;
'''
gap = which("gap")
if gap:
    p = subprocess.run([gap, "-q", "-b", "-T"], input=program, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=270)
    print(p.stdout, "GAP exit:", p.returncode)
else:
    print("GAP not on PATH")
    print("alternative tools:", {k: which(k) for k in ("sage", "julia", "cc")})
    print("Python backends:", {k: bool(find_spec(k)) for k in ("sage", "libgap", "numba")})
    roots = [Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg")]
    for root in roots:
        if root.is_dir():
            print("local table resources:", [str(p) for pat in
                  ("*ctbllib*", "*CTblLib*", "ctb*.tbl*", "tbl/ctb*.tbl*")
                  for p in root.glob(pat)][:20])
```
