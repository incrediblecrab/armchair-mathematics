```python
from fractions import Fraction as F
from itertools import permutations
from collections import Counter
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import subprocess
import sys

# First compute the entire 23-part section, distinguishing inversion from
# centralization. The ATLAS input is C_M(x) = <x> x S4 for x of order 23.
S = list(permutations(range(4)))
one = tuple(range(4))
def mul(g, h):
    return tuple(g[i] for i in h)

def order(g):
    h = g
    n = 1
    while h != one:
        h = mul(h, g)
        n += 1
    return n

threes = [t for t in S if order(t) == 3]
counts = Counter()
for g in S:
    centralizes = any(mul(g, t) == mul(t, g) for t in threes)
    inverts = any(mul(g, t) == mul(mul(t, t), g) for t in threes)
    counts["centralizer" if centralizes else "inversion only" if inverts else "miss"] += 1
print("23-section S4 counts:", dict(counts))
print("23-section ambient masses:", {s: F(2*n, 23*24) for s, n in counts.items()})
prime_classes = {19: 1, 31: 2, 41: 1, 47: 2, 59: 2, 71: 2}
assert all(p*q > 119 for p in [23, *prime_classes] for q in prime_classes if p != q)
lb = sum(F(k, p) for p, k in prime_classes.items()) + F(2*counts["miss"], 23*24)
print("certified lower bound:", lb, "excess over target:", lb-F(89, 325), flush=True)

gap = which("gap")
sage = which("sage")
if gap or sage:
    script = r'''
(function()
local m,h,a,n,id,t,f,lin,inner,all,added,miss,names,ord,cen,mass,
      root,check,j,k,cube,types,eligible,rows;
if LoadPackage("ctbllib") = fail then Print("NO CTBLLIB\n"); return; fi;
m := CharacterTable("M");
names := ClassNames(m); ord := OrdersClassRepresentatives(m);
cen := SizesCentralizers(m);
a := Position(List(names,LowercaseString),"3a");
n := 2*cen[a]; h := fail;
for id in ["3.F3+.2","3.Fi24'.2","M3"] do
  t := CharacterTable(id);
  if t <> fail and Size(t) = n then h := t; break; fi;
od;
if h = fail then
  for id in AllCharacterTableNames(Size,n) do
    t := CharacterTable(id);
    if GetFusionMap(t,m) <> fail then h := t; break; fi;
  od;
fi;
if h = fail then Print("NO NORMALIZER TABLE\n"); return; fi;
f := GetFusionMap(h,m);
if f = fail then Print("NO STORED FUSION: ",Identifier(h),"\n"); return; fi;
lin := Filtered(Irr(h),x->x[1]=1 and ForAny(x,v->v<>1));
if Length(lin)<>1 then Error("nonunique sign character"); fi;
inner := Set(f{Filtered([1..Length(f)],j->lin[1][j]=1)});
all := Set(f); added := Difference(all,inner);
miss := Difference([1..Length(names)],all);
mass := s->Sum(s,j->1/cen[j]);
if mass(inner)+mass(added)+mass(miss)<>1 then Error("mass mismatch"); fi;
cube := PowerMap(m,3);
types := Set([a,PowerMap(m,2)[a]]);
eligible := Filtered([1..Length(names)],j->Gcd(ord[j],6)=1);
root := [];
for j in [1..Length(names)] do
  if ord[j] mod 3=0 then
    k := ord[j]/3;
    if Gcd(k,6)=1 and PowerMap(m,k)[j] in types then AddSet(root,cube[j]); fi;
  fi;
od;
check := Intersection(all,eligible);
if root <> check then Error("power-map disagreement"); fi;
Print("table=",Identifier(h)," degree=",Size(m)/Size(h),"\n");
Print("centralizer hits: ",Length(inner)," classes; mass=",mass(inner),"\n");
Print("inversion-only hits: ",names{added},"; mass=",mass(added),"\n");
Print("coprime power-map check: ",Length(eligible)," classes; hits=",names{root},"\n");
rows := List(miss,j->[names[j],cen[j]]);
Print("missed [Monster class, centralizer order]: ",rows,"\n");
Print("D=",Size(m)*mass(miss)," delta=",mass(miss),
      " excess=",mass(miss)-89/325,"\n");
end)();
QUIT;
'''
    cmd = [gap] if gap else [sage, "-gap"]
    res = subprocess.run(cmd + ["-q", "-b", "-T"], input=script, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=220)
    print(res.stdout)
else:
    print("GAP/Sage executable not on PATH")
    print("relevant Python modules:",
          {s: find_spec(s) is not None for s in ("sage", "libgap", "mmgroup")})
    roots = [Path.cwd(), Path(sys.prefix)/"share", Path("/usr/share"),
             Path("/usr/local/share"), Path("/opt/homebrew/share")]
    for root in dict.fromkeys(roots):
        for pat in ("ctbllib*", "gap/pkg/[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*",
                    "gap*/pkg/[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*", "ctomonst.tbl*"):
            for p in root.glob(pat):
                print("local character-table resource:", p)
```
