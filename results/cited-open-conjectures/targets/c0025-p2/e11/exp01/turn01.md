```python
from fractions import Fraction
from itertools import permutations
from collections import Counter
from math import lcm
from shutil import which
from pathlib import Path
import subprocess

# In McL, each element x of order 2m, m odd, determines its involution
# t=x^m uniquely. In C(t)=2.A8, each coset over an element of order m
# in A8 contains exactly one such x with x^m=t.
a8 = Counter()
for p in permutations(range(8)):
    seen = set()
    lengths = []
    for i in range(8):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = p[j], k + 1
            lengths.append(k)
    if (8 - len(lengths)) % 2 == 0:
        a8[lcm(*lengths)] += 1
assert sum(a8.values()) == 20160
mass = {2*m: Fraction(n, 40320) for m, n in a8.items() if m % 2}
mass.update({9: Fraction(2, 27), 11: Fraction(2, 11)})  # supplied McL classes
orderG = 22275 * 40320
print("McL exact masses by element order:", sorted(mass.items()))
for absent in [(11, 14), (9, 14, 30), (9, 11, 30)]:
    b = sum(mass[m] for m in absent)
    d = orderG * b
    assert d.denominator == 1
    print("If H lacks orders", absent, ": delta >=", b,
          "; D >=", int(d), "; 325D-89|G| >=", 325*int(d)-89*orderG)

# Prefer exact subgroup incidence when installed: it resolves even the
# matches that an ambient Co3 conjugacy test cannot distinguish.
gap = which("gap")
if gap:
    program = r'''
ScanTom := function(s)
  local t,sub,m,o,l,norm,gen,proper,allmax,i,j,k,h,cyc,miss,d;
  t:=TableOfMarks(s);
  if t=fail then Print("NO MARK TABLE ",s,"\n"); return false; fi;
  sub:=SubsTom(t); m:=MarksTom(t); o:=OrdersTom(t); l:=Length(o);
  norm:=[]; gen:=[]; proper:=BlistList([1..l],[]);
  for i in [1..l] do
    norm[i]:=o[i]*m[i][Position(sub[i],i)];
    gen[i]:=o[i];
    for k in [1..Length(sub[i])] do
      j:=sub[i][k];
      if j<>i then
        if not (j<i) then Error("unexpected mark ordering"); fi;
        # Number of actual subgroups of type j inside subgroup i.
        h:=m[i][k]*norm[j]/o[i];
        if not IsInt(h) then Error("nonintegral incidence"); fi;
        gen[i]:=gen[i]-h*gen[j];
        if i<l then proper[j]:=true; fi;
      fi;
    od;
    if not (gen[i]=0 or gen[i]=Phi(o[i])) then Error("generator count"); fi;
  od;
  cyc:=Filtered([1..l],j->gen[j]>0);
  if Sum(cyc,j->o[l]/norm[j]*gen[j])<>o[l] then Error("class sum"); fi;
  allmax:=Filtered([1..l-1],i->not proper[i]);
  Print("MARK TABLE ",s," order=",o[l]," maximal rows=",Length(allmax),"\n");
  for i in allmax do
    miss:=Difference(cyc,sub[i]);
    d:=Sum(miss,j->o[l]/norm[j]*gen[j]);
    Print(s," Hrow=",i," index=",o[l]/o[i]," D=",d," delta=",d/o[l],
          " margin=",325*d-89*o[l]," omitted(row,order,normalizer)=",
          List(miss,j->[j,o[j],norm[j]]),"\n");
  od;
  return true;
end;;
ScanFusion := function(s)
  local t,i,id,h,f,img,miss,sz,d;
  t:=CharacterTable(s);
  if t=fail then Print("NO CHARACTER TABLE ",s,"\n"); return; fi;
  if not HasMaxes(t) then Print("NO MAXIMAL LIST ",s,"\n"); return; fi;
  sz:=SizesConjugacyClasses(t);
  for i in [1..Length(Maxes(t))] do
    id:=Maxes(t)[i]; h:=CharacterTable(id);
    if h=fail then Print("NO H TABLE ",s," ",i," ",id,"\n"); continue; fi;
    f:=GetFusionMap(h,t);
    if f=fail or not ForAll(f,IsInt) then
      Print("NO UNIQUE STORED MAP ",s," ",i," ",id,"\n"); continue;
    fi;
    img:=Set(f); miss:=Difference([1..Length(sz)],img); d:=Sum(sz{miss});
    Print("STORED FUSION ",s," ",i," ",id," index=",Size(t)/Size(h),
          " D=",d," delta=",d/Size(t)," margin=",325*d-89*Size(t),
          " omitted=",ClassNames(t){miss},"\n");
  od;
end;;
haveTom:=LoadPackage("tomlib")=true;;
haveChars:=LoadPackage("ctbllib")=true;;
for s in ["McL","HS"] do
  done:=false;
  if haveTom then done:=ScanTom(s); fi;
  if not done and haveChars then ScanFusion(s); fi;
od;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b", "-T"], input=program,
                            capture_output=True, text=True, timeout=220)
    print(result.stdout)
    if result.returncode or result.stderr:
        print("GAP status:", result.returncode, result.stderr[:3000])
else:
    print("No GAP executable. Local task data:",
          sorted(p.name for p in Path(".").iterdir()
                 if any(k in p.name.lower() for k in
                        ("mcl", "higman", "co3", "tomlib", "ctbllib", "atlas", "golay"))))
```
