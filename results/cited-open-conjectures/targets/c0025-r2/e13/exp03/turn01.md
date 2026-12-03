```python
from pathlib import Path
from math import prod
from shutil import which
import subprocess
import sys

q = 2
G = q**36 * prod(q**d - (-1)**d for d in (2, 5, 6, 8, 9, 12)) // 3
H = q**24 * prod(q**d - 1 for d in (2, 6, 8, 12))
assert G % H == 0
print("|G|, |H|, degree:", G, H, G // H, flush=True)

gap = which("gap")
sage = which("sage")
cmd = [gap] if gap else ([sage, "-gap"] if sage else None)
if cmd:
    script = r'''
test := function()
  local g,h,a,f,k,b,og,oa,sz,all,outer,ts,t,j,m,sq,oddA,oddG,
        images,labels,hit,miss,i,oddD,evenD,d,src;
  if LoadPackage("ctbllib") = fail then Print("NO CTBLLIB\n"); return; fi;
  g:=CharacterTable("2E6(2)"); h:=CharacterTable("F4(2)");
  a:=CharacterTable("2E6(2).2");
  if fail in [g,h,a] then Print("MISSING TABLE\n"); return; fi;
  Print("Tables: ", List([h,g,a],Identifier), "\n");
  f:=GetFusionMap(h,g); k:=GetFusionMap(g,a); b:=GetFusionMap(h,a);
  Print("Stored H->G, G->A, H->A: ",List([f,k,b],x->x<>fail),"\n");
  if k=fail then return; fi;
  og:=OrdersClassRepresentatives(g); oa:=OrdersClassRepresentatives(a);
  sz:=SizesConjugacyClasses(g); all:=[1..Length(og)];
  outer:=Difference([1..Length(oa)],Set(k));
  ts:=Filtered(outer,j->oa[j]=2 and SizesCentralizers(a)[j]=2*Size(h));
  Print("Graph involution positions: ",ts,"\n");
  if Length(ts)<>1 then return; fi;
  t:=ts[1]; sq:=PowerMap(a,2); oddA:=[];
  for j in outer do
    m:=QuoInt(oa[j],2);
    if m mod 2=1 and ( (m=1 and j=t) or
         (m>1 and PowerMap(a,m)[j]=t) ) then AddSet(oddA,sq[j]); fi;
  od;
  oddG:=Filtered(all,i->k[i] in oddA);
  if not ForAll(oddG,i->og[i] mod 2=1 and Number(k,j->j=k[i])=1)
    then Error("unexpected splitting in the power-map mask"); fi;
  images:=[]; labels:=[];
  if f<>fail then Add(images,Set(f)); Add(labels,"H->G"); fi;
  if b<>fail then
    Add(images,Filtered(all,i->k[i] in b)); Add(labels,"H->A pulled back to G");
  fi;
  Print("Odd hit positions from powers: ",oddG,"\n");
  for src in [1..Length(images)] do
    hit:=images[src];
    if Filtered(hit,i->og[i] mod 2=1)<>oddG or
       not ForAll(hit,i->Number(k,j->j=k[i])=1) then
      Print("Embedding mismatch: ",labels[src],"; odd differences ",
            Difference(Filtered(hit,i->og[i] mod 2=1),oddG)," / ",
            Difference(oddG,hit),"\n");
    else
      miss:=Difference(all,hit);
      oddD:=Sum(Filtered(miss,i->og[i] mod 2=1),i->sz[i]);
      evenD:=Sum(Filtered(miss,i->og[i] mod 2=0),i->sz[i]);
      d:=oddD+evenD;
      if Sum(sz)<>Size(g) then Error("class sizes do not sum to |G|"); fi;
      Print("CERTIFICATE source=",labels[src],"; t=",ClassNames(a)[t],"\n");
      Print("hit positions=",hit,"\nmiss positions=",miss,"\n");
      Print("odd D=",oddD,"; even D=",evenD,"; D=",d,"; |G|=",Size(g),
            "; delta=",d/Size(g),"; 325D-89|G|=",325*d-89*Size(g),"\n");
    fi;
  od;
end;;
test();
QUIT;
'''
    result = subprocess.run(cmd + ["-q", "-b", "-T"], input=script, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=240)
    print(result.stdout, "GAP exit:", result.returncode)
else:
    roots = {Path.cwd(), Path(sys.prefix) / "share/gap", Path("/usr/share/gap"),
             Path("/usr/local/share/gap"), Path("/opt/homebrew/share/gap")}
    for root in sorted(roots):
        if root.is_dir():
            for pattern in ("ctbllib*", "pkg/[Cc][Tt][Bb][Ll]*",
                            "*/ctbllib*", "*2[Ee]6*", "*[Ff]4(2)*",
                            "*ctbl*.tar*", "*.tbl", "*.ctb", "*.json.gz"):
                for p in sorted(root.glob(pattern))[:15]:
                    print("Local table resource:", p)
    print("No GAP or Sage executable on PATH.")
```
