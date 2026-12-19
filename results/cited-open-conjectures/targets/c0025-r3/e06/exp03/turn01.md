```python
from pathlib import Path
from importlib.util import find_spec
import shutil
import subprocess
import sys

gap = shutil.which("gap")
sage = shutil.which("sage")

if gap or sage:
    script = r'''
SizeScreen([4096,100]);;
LoadPackage("ctbllib");;
g := CharacterTable("Fi24'");;
h := CharacterTable("Fi23");;
c := SizesCentralizers(g);;
o := OrdersClassRepresentatives(g);;
names := ClassNames(g);;
idx := [1..Length(c)];;
Assert(0, Size(g)/Size(h) = 306936);
f := GetFusionMap(h,g);;
if f <> fail then
    fp := List(idx,i->0);;
    ch := SizesCentralizers(h);;
    for j in [1..Length(f)] do
        fp[f[j]] := fp[f[j]] + c[f[j]]/ch[j];
    od;
    Assert(0, ForAll(fp,IsInt));
fi;
terms := Filtered(Irr(g),x->x[1] in [1,57477,249458]);;
Print("constituent degrees: ",List(terms,x->x[1]),"\n");
if SortedList(List(terms,x->x[1])) = [1,57477,249458] then
    pc := List(idx,i->Sum(terms,x->x[i]));;
    if f = fail then fp := pc; else Assert(0,fp=pc); fi;
fi;
Assert(0,fp[1]=306936 and ForAll(fp,x->IsInt(x) and x>=0));
Assert(0,Sum(idx,i->fp[i]/c[i])=1 and Sum(idx,i->fp[i]^2/c[i])=3);
z := Filtered(idx,i->fp[i]=0);;
Assert(0,ForAll(idx,i->o[i] mod 29 <> 0 or i in z));
d := Sum(z,i->1/c[i]);;
Print("stored Fi23 fusion used: ",f<>fail,"\n");
Print("zero classes (Fi24' label, centralizer): ",List(z,i->[names[i],c[i]]),"\n");
Print("odd subtotal: ",Sum(Filtered(z,i->o[i] mod 2=1),i->1/c[i]),"\n");
Print("derangements: ",Size(g)*d," / ",Size(g),"\ndelta: ",d,
      "\ndelta - 89/325: ",d-89/325,"\n");

a := CharacterTable("Fi24'.2");;
if a=fail then a:=CharacterTable("Fi24"); fi;
if a<>fail then
    emb := GetFusionMap(g,a);;
    if emb<>fail then
        oa := OrdersClassRepresentatives(a);;
        outside := Difference([1..Length(oa)],Set(emb));;
        ts := Filtered(outside,j->oa[j]=2 and SizesConjugacyClasses(a)[j]=306936);;
        Assert(0,Length(ts)=1);
        sq := PowerMap(a,2);;
        roots := [];;
        for j in outside do
            n := oa[j]/2;
            if n mod 2=1 and (n=1 or PowerMap(a,n)[j]=ts[1]) then
                AddSet(roots,sq[j]);
            fi;
        od;
        odd := Filtered(idx,i->o[i] mod 2=1);;
        Assert(0,ForAll(odd,i->(emb[i] in roots)=(fp[i]>0)));
        Print("outer Fischer class: ",ClassNames(a)[ts[1]],
              "; power-map check agrees on all ",Length(odd)," odd-order classes\n");
    fi;
fi;
QUIT;
'''
    cmd = [gap] if gap else [sage, "-gap"]
    p = subprocess.run(cmd + ["-q", "-b", "-r", "-T"], input=script,
                       text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=220)
    print(p.stdout, end="")
else:
    print("No GAP or Sage executable.")
    print("Installed alternative interfaces:",
          [m for m in ("libgap", "sage", "juliacall", "mmgroup")
           if find_spec(m) is not None])
    print("Other algebra executables:",
          [m for m in ("magma", "julia", "oscar") if shutil.which(m)])
    roots = {Path.cwd(), Path(sys.prefix) / "share", Path("/usr/share"),
             Path("/usr/local/share"), Path("/opt/homebrew/share")}
    patterns = ("ctbllib*", "gap/pkg/[cC][tT][bB][lL]*",
                "gap*/pkg/[cC][tT][bB][lL]*", "gap*/tbl/cto*fisc*",
                "*[fF][iI]24*", "*[fF][iI]23*")
    hits = {p for root in roots for pattern in patterns for p in root.glob(pattern)}
    hits.update(Path("/var/cache/apt/archives").glob("gap-character-tables*.deb"))
    print("Local character-table resources:", sorted(map(str, hits)))
```
