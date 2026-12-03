```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import subprocess

gap = which("gap")
if gap:
    script = r'''
SizeScreen([4096,24]);;
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  for id in ["B","M"] do
    g := CharacterTable(id);;
    ns := ClassNames(g);; os := OrdersClassRepresentatives(g);;
    cs := SizesCentralizers(g);; ss := SizesConjugacyClasses(g);;
    ix := [1..Length(os)];; odd := Filtered(ix,i->IsOddInt(os[i]));;
    if Sum(ss) <> Size(g) then Error("bad class equation"); fi;
    for label in ["2a","2b"] do
      t := Position(List(ns,LowercaseString),label);;
      hit := [];;
      for l in Filtered(ix,i->os[i] mod 4 = 2) do
        m := os[l]/2;;
        if PowerMap(g,m)[l] = t then
          AddSet(hit,PowerMap(g,m+1)[l]);
        fi;
      od;
      om := Difference(odd,hit);; d0 := Sum(ss{om});;
      Print(id," ",label," degree=",ss[t]," odd_missed=",ns{om},
            " odd_mass=",d0/Size(g)," odd_margin=",325*d0-89*Size(g),"\n");
      if 325*d0 < 89*Size(g) then
        verified := false;;
        for hid in Maxes(g) do
          h := CharacterTable(hid);;
          if h <> fail and Size(h) = cs[t] then
            f := GetFusionMap(h,g);;
            if f <> fail then
              z := Filtered([1..Length(f)],j->SizesConjugacyClasses(h)[j]=1
                      and OrdersClassRepresentatives(h)[j]=2 and f[j]=t);;
              if Length(z)>0 then
                missed := Difference(ix,Set(f));;
                if Intersection(odd,missed) <> om then Error("odd screen disagrees"); fi;
                d := Sum(ss{missed});;
                Print("INCLUSION ",Identifier(h)," -> ",id," central_class=",z,
                      " missed=",ns{missed}," centralizers=",cs{missed},
                      " D=",d," |G|=",Size(g)," delta=",d/Size(g),
                      " margin=",325*d-89*Size(g),"\n");
                verified := true;;
                break;
              fi;
            fi;
          fi;
        od;
        if not verified then Print("NO VERIFIED STORED FUSION ",id," ",label,"\n"); fi;
      fi;
    od;
  od;
fi;
QUIT;
'''
    p = subprocess.run([gap, "-q", "-b", "-T"], input=script, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=245)
    print(p.stdout, "exit", p.returncode)
else:
    print("GAP not on PATH")
    print("alternate software:", {k: which(k) for k in ("sage","gap.sh","magma")})
    print("Python backends:", {k: bool(find_spec(k)) for k in
                               ("libgap","sage","sageall","gappy","mmgroup")})
for root in map(Path, (".","/usr/share/gap","/usr/local/share/gap",
                       "/opt/homebrew/share/gap","/usr/share/sagemath","/opt/gap")):
    if root.is_dir():
        matches = [str(x) for pat in ("**/ctospora.tbl*","**/ctomonst.tbl*",
                                      "**/ctbllib*/PackageInfo.g","**/CTblLib*/PackageInfo.g")
                   for x in root.glob(pat)]
        print("table resources:", str(root), matches[:20])
```
