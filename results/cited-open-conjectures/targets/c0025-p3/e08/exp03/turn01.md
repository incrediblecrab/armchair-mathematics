```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from subprocess import run, TimeoutExpired

gap = which("gap")
sage = which("sage")
print("Local algebra tools:", {p: which(p) for p in ("gap", "sage", "magma")})
cmd = [gap, "-q", "-b", "-T"] if gap else ([sage, "-gap", "-q", "-b", "-T"] if sage else None)

if cmd:
    script = r'''
if LoadPackage("ctbllib") = fail then
  Print("No local character table library\n");
  QUIT_GAP(1);
fi;
for spec in [["Ru",4060,783,3276],["Suz",1782,780,1001]] do
  t := CharacterTable(spec[1]);;
  if t = fail then Error("Missing ambient table"); fi;
  names := ClassNames(t);;
  s := SizesConjugacyClasses(t);;
  N := Size(t);;
  irr := Irr(t);;
  candidates := [];;
  for a in Filtered(irr,x->x[1]=spec[3]) do
    for b in Filtered(irr,x->x[1]=spec[4]) do
      v := List([1..Length(s)],i->1+a[i]+b[i]);;
      if ForAll(v,x->IsInt(x) and x>=0) then AddSet(candidates,v); fi;
    od;
  od;
  Print(spec[1]," rank-three character candidates: ",Length(candidates),"\n");
  for hname in Maxes(t) do
    h := CharacterTable(hname);;
    if h <> fail and Size(h)*spec[2]=N then
      fus := GetFusionMap(h,t);;
      if fus <> fail then
        v := List(s,x->0);;
        for i in [1..Length(fus)] do
          j := fus[i];;
          v[j] := v[j]+SizesCentralizers(t)[j]/SizesCentralizers(h)[i];;
        od;
        if not v in candidates then Error("Fusion/character disagreement"); fi;
        candidates := [v];;
        Print("Point stabilizer: ",hname,"\n");
        break;
      fi;
    fi;
  od;
  if Length(candidates)=0 then Error("No viable permutation character"); fi;
  for v in candidates do
    m := List([0..2],k->Sum([1..Length(s)],i->s[i]*v[i]^k));;
    if v[1]<>spec[2] or m<>[N,N,3*N] then Error("Moment mismatch"); fi;
    D := Sum(Filtered([1..Length(s)],i->v[i]=0),i->s[i]);;
    Print("class,size,f: ",List([1..Length(s)],i->[names[i],s[i],v[i]]),"\n");
    Print("RESULT ",spec[1]," moments=",m," D=",D," delta=",D/N,
          " 325D-89N=",325*D-89*N,"\n");
  od;
od;
QUIT_GAP(0);
'''
    try:
        p = run(cmd, input=script, text=True, capture_output=True, timeout=220)
        print(p.stdout, p.stderr, "exit:", p.returncode)
    except TimeoutExpired as e:
        print("Local GAP timed out:", e.stdout)
else:
    print("Local Python alternatives:",
          {m: find_spec(m) is not None for m in ("libgap", "sage", "mmgroup", "galois", "pynauty")})
    roots = [Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/gap"),
             Path("/var/cache/apt/archives")]
    for root in roots:
        if root.is_dir():
            hits = set()
            for pat in ("*ctbllib*", "*character*table*", "*atlasrep*", "*primgrp*",
                        "RuG1*", "SuzG1*", "Ru.*", "Suz.*", "ctoa*.tbl*"):
                hits.update(p.name for p in root.glob(pat))
            print("Relevant local data in", root, sorted(hits))
```
