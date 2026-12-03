```python
from fractions import Fraction
from pathlib import Path
from shutil import which
import subprocess

G = 4_030_387_200
n = 2058
H = 2 * 4**4 * (4**2 - 1) * (4**4 - 1)
assert G == H*n and H % 7 != 0
print("degree, stabilizer order, least D excluding this action:",
      n, H, (89*G + 324)//325)

gap = which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("He");;
  s := SizesConjugacyClasses(t);;
  o := OrdersClassRepresentatives(t);;
  names := ClassNames(t);;
  N := Size(t);;
  if N <> 4030387200 or Sum(s) <> N then Error("wrong ambient table"); fi;
  seven := Filtered([1..Length(s)], i -> o[i] mod 7 = 0);;
  L := Sum(s{seven});;
  Print("7-divisible (class,size): ", List(seven,i->[names[i],s[i]]), "\n");
  Print("L=", L, "  L/N=", L/N, "  325L-89N=",325*L-89*N,"\n");
  for id in Maxes(t) do
    h := CharacterTable(id);
    if h <> fail and 2058*Size(h) = N then
      m := GetFusionMap(h,t);
      if m <> fail then
        f := List(s, x->0);
        a := SizesConjugacyClasses(h);
        for j in [1..Length(m)] do f[m[j]] := f[m[j]] + a[j]; od;
        f := List([1..Length(s)], i -> 2058*f[i]/s[i]);
        if f[1] <> 2058 or not ForAll(f,IsInt) or Sum(List([1..Length(s)],i->s[i]*f[i])) <> N then
          Error("fixed-coset certificate failed");
        fi;
        z := Filtered([1..Length(s)],i->f[i]=0);
        D := Sum(s{z});
        Print("stabilizer=",id," fixed counts=",f,"\n");
        Print("zero classes=",names{z},"  D=",D,"  delta=",D/N,
              "  325D-89N=",325*D-89*N,"\n");
      fi;
    fi;
  od;
else
  Print("CTblLib unavailable\n");
fi;
QUIT;
'''
    run = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                         capture_output=True, timeout=100)
    print(run.stdout, run.stderr)
else:
    print("No GAP executable. Local Held data candidates:",
          [str(p) for p in Path.cwd().glob("**/*")
           if p.is_file() and (p.name.lower().startswith(("hegroup", "he.", "he-", "hegp", "hegel", "ctosp"))
                               or "2058" in p.name or "held" in p.name.lower())][:50])
```
