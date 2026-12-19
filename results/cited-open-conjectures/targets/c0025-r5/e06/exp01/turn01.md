```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from subprocess import run, TimeoutExpired
from fractions import Fraction

N = 448345497600
H = 4**6 * (4**6 - 1) * (4**2 - 1)
assert N == 1782 * H
print("Suz order, G2(4) order, degree:", N, H, N // H, flush=True)

gap = which("gap")
if gap:
    program = r'''
SetUserPreference("AtlasRep","AtlasRepAccessRemoteFiles",false);;
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("Suz");;
  h := CharacterTable("G2(4)");;
  n := Size(t);; s := SizesConjugacyClasses(t);;
  names := ClassNames(t);;
  if n <> 448345497600 or n/Size(h) <> 1782 then Error("wrong action"); fi;
  cand := [];;
  for a in Filtered(Irr(t),x->x[1]=780) do
    for b in Filtered(Irr(t),x->x[1]=1001) do
      v := List([1..Length(s)],i->1+a[i]+b[i]);
      if ForAll(v,x->IsInt(x) and x>=0) then AddSet(cand,v); fi;
    od;
  od;
  fus := GetFusionMap(h,t);;
  if fus <> fail then
    v := List(s,x->0);;
    for j in [1..Length(fus)] do
      i := fus[j];
      v[i] := v[i]+SizesCentralizers(t)[i]/SizesCentralizers(h)[j];
    od;
    if not v in cand then Error("fusion disagrees with character sum"); fi;
    cand := [v];;
    Print("Independent G2(4) fusion check passed\n");
  fi;
  Print("Number of distinct admissible fixed-count rows: ",Length(cand),"\n");
  for f in cand do
    d := Sum(Filtered([1..Length(s)],i->f[i]=0),i->s[i]);
    m1 := Sum([1..Length(s)],i->s[i]*f[i]);
    m2 := Sum([1..Length(s)],i->s[i]*f[i]^2);
    if Sum(s)<>n or m1<>n or m2<>3*n then Error("moment mismatch"); fi;
    for i in [1..Length(s)] do
      Print(names[i]," ",s[i]," ",f[i],"\n");
    od;
    Print("D=",d," delta=",d/n," sign-test=",325*d-89*n,
          " moments=",m1,",",m2,"\n");
  od;
  if LoadPackage("atlasrep") <> fail then
    g := AtlasGroup("Suz",NrMovedPoints,1782);;
    p := AtlasProgram("Suz","classes");;
    if g<>fail and p<>fail then
      reps := ResultOfStraightLineProgram(p.program,GeneratorsOfGroup(g));;
      direct := List(reps,x->1782-NrMovedPoints(x));;
      Print("Direct representative counts: ",direct,"\n");
      if IsBound(p.outputs) then Print("ATLAS program output labels: ",p.outputs,"\n"); fi;
    else
      Print("Degree-1782 generators or class program not cached locally\n");
    fi;
  fi;
else
  Print("No GAP character-table package\n");
fi;
QUIT;
'''
    try:
        job = run([gap, "-q", "-b"], input=program, text=True,
                  capture_output=True, timeout=220)
        print(job.stdout, job.stderr)
    except TimeoutExpired as exc:
        print("GAP timed out; partial output:", exc.stdout)
else:
    print("GAP not on PATH")

print("Other local algebra backends:",
      {p: find_spec(p) is not None for p in ("sage", "libgap", "mmgroup", "galois")})
roots = [Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
         Path("/opt/homebrew/share/gap")]
for root in roots:
    if root.is_dir():
        for pattern in ("**/ctospora.tbl*", "**/ctosuz*.tbl*", "**/SuzG1*",
                        "**/suzg1*", "**/ctbllib*/data/ctprimar.tbl*"):
            for path in root.glob(pattern):
                print("Local data:", path)
```
