```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
import subprocess

N, n = 4030387200, 2058
h = 2 * 4**4 * (4**2 - 1) * (4**4 - 1)
assert n * h == N
print("Sp4(4):2 order, index:", h, n, flush=True)

print("Executables:", {x: which(x) for x in ("gap", "sage", "magma", "julia", "gp")})
print("Python modules:", {x: find_spec(x) is not None
                          for x in ("libgap", "sage", "gappy", "juliacall", "mmgroup")})
for root in (Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/homebrew/share/gap"), Path("/usr/share/atlasrep")):
    if root.is_dir():
        for pattern in ("**/H[eE]G1-p2058*", "**/hegn*2058*", "**/ctospora*",
                        "**/ctprimar*", "**/primgrp*/PackageInfo.g",
                        "**/tomlib*/PackageInfo.g", "**/atlasrep*/PackageInfo.g"):
            for p in root.glob(pattern):
                print("Local group data:", p, flush=True)

if which("gap"):
    code = r'''
SetUserPreference("AtlasRep","AtlasRepAccessRemoteFiles",false);;
N := 4030387200;; n := 2058;;
if LoadPackage("ctbllib") = true then
  t := CharacterTable("He");;
  if t <> fail then
    names := ["HeM1","S4(4).2","Sp4(4).2"];;
    if HasMaxes(t) then names := Union(names,Maxes(t)); fi;
    for name in names do
      h := CharacterTable(name);
      if h <> fail and Size(h)*n = N then
        fus := GetFusionMap(h,t);
        Print("Stabilizer table ",Identifier(h)," -> ",Identifier(t),
              ", stored fusion: ",fus,"\n");
        if fus <> fail then
          s := SizesConjugacyClasses(t);;
          m := List(s,x->0);;
          hs := SizesConjugacyClasses(h);;
          for j in [1..Length(hs)] do m[fus[j]] := m[fus[j]]+hs[j]; od;
          f := List([1..Length(s)],i->n*m[i]/s[i]);;
          if not (Sum(s)=N and Sum(m)=Size(h) and f[1]=n and
                  ForAll(f,x->IsInt(x) and x>=0) and
                  Sum([1..Length(s)],i->s[i]*f[i])=N) then Error("bad fusion"); fi;
          Print("ATLAS rows [class,size,fixed]: ",
                List([1..Length(s)],i->[ClassNames(t)[i],s[i],f[i]]),"\n");
          D := Sum(Filtered([1..Length(s)],i->f[i]=0),i->s[i]);;
          Print("Table result [D,delta,margin]: ",[D,D/N,325*D-89*N],"\n");
          break;
        fi;
      fi;
    od;
  fi;
fi;
g0 := fail;;
if LoadPackage("atlasrep") = true then
  g0 := AtlasGroup("He",NrMovedPoints,n);
fi;
if g0=fail and LoadPackage("primgrp")=true then
  candidates := AllPrimitiveGroups(DegreeOperation,n,Size,N);;
  if Length(candidates)=1 then g0 := candidates[1]; fi;
fi;
if g0<>fail then
  g := Group(ShallowCopy(GeneratorsOfGroup(g0)));;
  orb := Orbit(g,1);;
  if Set(orb)<>[1..n] or NrMovedPoints(g)<>n or Size(g)<>N then
    Error("wrong permutation action");
  fi;
  Print("Verified orbit and permutation group order: ",[Length(orb),Size(g)],"\n");
  cc := ConjugacyClasses(g);;
  reps := List(cc,Representative);;
  s := List(cc,Size);;
  f := List(reps,r->Number(orb,i->i^r=i));;
  types := List(reps,CycleStructurePerm);;
  if Sum(s)<>N or Sum([1..Length(s)],i->s[i]*f[i])<>N then Error("bad totals"); fi;
  for i in [1..Length(cc)] do
    for j in [1..i-1] do
      if s[i]=s[j] and types[i]=types[j] and IsConjugate(g,reps[i],reps[j]) then
        Error("duplicate class");
      fi;
    od;
  od;
  Print("Permutation rows [order,size,fixed]: ",
        List([1..Length(cc)],i->[Order(reps[i]),s[i],f[i]]),"\n");
  D := Sum(Filtered([1..Length(s)],i->f[i]=0),i->s[i]);;
  Print("Permutation result [D,delta,margin]: ",[D,D/N,325*D-89*N],"\n");
else
  Print("No local degree-2058 permutation source loaded.\n");
fi;
QUIT;
'''
    try:
        p = subprocess.run([which("gap"), "-q", "-b", "-T"], input=code,
                           text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=265)
        print(p.stdout, "GAP exit:", p.returncode)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(errors="replace"), "GAP timed out")
```
