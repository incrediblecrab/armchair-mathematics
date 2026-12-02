```python
from pathlib import Path
from fractions import Fraction
from shutil import which
from importlib.util import find_spec
import gzip
import subprocess
import sys

H = 4**6 * (4**6 - 1) * (4**2 - 1)
G = 1782 * H
print("degree, stabilizer order, group order:", 1782, H, G)
print("counterexample requires D strictly below", Fraction(89 * G, 325))

gap = which("gap") or which("gap.sh")
sage = which("sage")
program = r'''
(function()
  local t,h,f,s,o,n,z,d,d11,irr,a,b,x,y,v,i,w,candidates,show;
  if LoadPackage("ctbllib") = fail then
    Print("No GAP character-table package\n"); return;
  fi;
  t := CharacterTable("Suz"); h := CharacterTable("G2(4)");
  if t = fail then Print("No Suz table\n"); return; fi;
  s := SizesConjugacyClasses(t); o := OrdersClassRepresentatives(t);
  n := ClassNames(t);
  show := function(v)
    local z,d,d11;
    if not (v[1]=1782 and Sum([1..Length(s)],i->s[i]*v[i])=Size(t)
      and Sum([1..Length(s)],i->s[i]*v[i]^2)=3*Size(t)) then
      Error("vertex character failed its degree or moment checks");
    fi;
    z := Filtered([1..Length(s)],i->v[i]=0);
    d := Sum(s{z}); d11 := Sum(s{Filtered(z,i->o[i]=11)});
    Print("zero classes [label,size]: ",List(z,i->[n[i],s[i]]),"\n");
    Print("[D11,Dother,D,delta,325D-89|G|]: ",
          [d11,d-d11,d,d/Size(t),325*d-89*Size(t)],"\n");
  end;
  f := fail;
  if h <> fail then f := GetFusionMap(h,t); fi;
  if f <> fail then
    v := List(s,i->0);
    w := SizesConjugacyClasses(h);
    for i in [1..Length(f)] do v[f[i]] := v[f[i]] + w[i]; od;
    v := List([1..Length(s)],i->v[i]*1782/s[i]);
    if not ForAll(v,IsInt) then Error("nonintegral fixed counts"); fi;
    Print("Source: stored G2(4) -> Suz fusion\n");
    show(v);
    Print("Constituent degrees: ",
      List(Filtered(Irr(t),x->ScalarProduct(t,x,ClassFunction(t,v))<>0),
           x->x[1]),"\n");
    return;
  fi;
  irr := Irr(t);
  a := Filtered(irr,x->x[1]=780); b := Filtered(irr,x->x[1]=1001);
  candidates := [];
  for x in a do for y in b do
    v := List([1..Length(s)],i->1+x[i]+y[i]);
    if ForAll(v,j->IsInt(j) and j>=0) then AddSet(candidates,v); fi;
  od; od;
  Print("Nonnegative integral candidate vertex characters: ",
        Length(candidates),"\n");
  for v in candidates do show(v); od;
end)();
QUIT;
'''
if gap or sage:
    cmd = [gap, "-q", "-T"] if gap else [sage, "-gap", "-q", "-T"]
    p = subprocess.run(cmd, input=program, text=True, capture_output=True,
                       timeout=160)
    print(p.stdout, p.stderr)
    if "zero classes [label,size]" in p.stdout:
        sys.exit(0)

# Check for packaged tables even if GAP itself is not on PATH.
print("available backends:", {k: which(k) is not None
                               for k in ("gap", "sage", "g++", "cc")})
print("Python backends:", {k: find_spec(k) is not None
                            for k in ("libgap", "sage", "mmgroup", "pynauty")})
roots = [Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
         Path(sys.prefix)/"share/gap/pkg", Path("/opt/homebrew/share/gap/pkg")]
dirs = {p for r in roots if r.is_dir() for pat in
        ("ctbllib*", "CTblLib*", "gap-ctbllib*", "pkg/ctbllib*") for p in r.glob(pat)}
for r in roots[:1]:
    dirs.update(p.parent.parent for p in r.glob("**/ctospora.tbl*"))
for p in sorted(dirs):
    for f in sorted(p.glob("**/cto*.tbl*")):
        op = gzip.open if f.suffix == ".gz" else open
        with op(f, "rt", encoding="latin1") as fh:
            data = fh.read()
        if '"Suz"' in data:
            j = data.index('"Suz"')
            print("Suz table data:", f, repr(data[max(0,j-40):j+180]))
print("Local task data:", [p.name for p in Path.cwd().iterdir()
      if any(s in p.name.lower() for s in ("suz", "atlas", "ctbl", "golay", "g2"))])
```
