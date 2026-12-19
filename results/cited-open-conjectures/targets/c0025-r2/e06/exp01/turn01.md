```python
from pathlib import Path
from shutil import which
from subprocess import run

gap = which("gap")
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then Error("CTblLib unavailable"); fi;
g := CharacterTable("Ru");;
hs := List(Maxes(g), CharacterTable);;
hs := Filtered(hs, t -> t <> fail and Size(t)*4060 = Size(g));;
if Length(hs) <> 1 then Error("degree does not identify a unique table"); fi;
h := hs[1];;
f := GetFusionMap(h,g);;
if f = fail then Error("no stored embedding fusion"); fi;
s := Filtered(Irr(h), x -> x[1]=1 and x<>TrivialCharacter(h));;
if Length(s)<>1 then Error("expected a unique nontrivial linear character"); fi;
s := s[1];;
cg := SizesCentralizers(g);; ch := SizesCentralizers(h);;
sz := SizesConjugacyClasses(g);; names := ClassNames(g);;
pi := List([1..Length(cg)], i -> cg[i]*Sum(Positions(f,i),j->1/ch[j]));;
pi0 := List([1..Length(cg)], i ->
    cg[i]*Sum(Positions(f,i), j -> (1+s[j])/ch[j]));;
if not ForAll(Concatenation(pi,pi0), x->IsInt(x) and x>=0)
   or pi[1]<>4060 or pi0[1]<>8120 or Sum(sz)<>Size(g)
   or Sum([1..Length(sz)],i->sz[i]*pi[i])<>Size(g)
   or Sum([1..Length(sz)],i->sz[i]*pi[i]^2)<>3*Size(g)
then Error("coset character checks failed"); fi;
z := Positions(pi,0);;
outer := Filtered([1..Length(sz)],i->pi[i]>0 and pi0[i]=0);;
d := Sum(sz{z});; recovered := Sum(sz{outer});;
Print("tables: ",Identifier(h)," -> ",Identifier(g),"\n");
Print("class | size | fixed on G/H | fixed on G/H'\n");
for i in [1..Length(sz)] do
    Print(names[i]," ",sz[i]," ",pi[i]," ",pi0[i],"\n");
od;
Print("zero classes: ",names{z},"\nouter-only: ",names{outer},"\n");
Print("recovered=",recovered," proportion=",recovered/Size(g),"\n");
Print("D=",d," |Ru|=",Size(g)," delta=",d/Size(g),
      " 325D-89|Ru|=",325*d-89*Size(g),"\n");
QUIT;
'''
    result = run([gap, "-q", "-r", "-T", "-b"], input=program,
                 text=True, capture_output=True, timeout=160)
    print(result.stdout)
    if result.stderr:
        print(result.stderr[:2500])
else:
    print("No GAP executable on PATH.")

from importlib.util import find_spec
print("Alternative engines:", {k: bool(find_spec(k)) for k in
                               ("libgap", "sage", "juliacall")})
for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/sagemath")):
    if root.is_dir():
        for pattern in ("*[Cc][Tt]bl*", "*[Aa]tlas*", "*[Pp]rim[Gg]rp*",
                        "Ru*", "ctospora.tbl*", "*/data/ctospora.tbl*"):
            for p in sorted(root.glob(pattern))[:12]:
                print("Local group data:", p)
```
