```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec

actions = [
    ("Fi22", (1, 429, 3080), 3510),
    ("Fi23", (1, 782, 30888), 31671),
    ("Fi24'", (1, 57477, 249458), 306936),
]
for name, degrees, n in actions:
    assert sum(degrees) == n
    print(name, "degree", n)

gap = which("gap")
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then Error("missing CTblLib"); fi;
for a in [["Fi22",[1,429,3080],3510],["Fi23",[1,782,30888],31671],
          ["Fi24'",[1,57477,249458],306936]] do
  t := CharacterTable(a[1]);;
  if t = fail then Error("missing table ",a[1]); fi;
  rows := List(a[2], d -> Filtered(Irr(t), x -> x[1] = d));;
  if not ForAll(rows, r -> Length(r) = 1) then
    Print(a[1]," row multiplicities ",List(rows,Length),"\n");
    continue;
  fi;
  p := Sum(List(rows,r -> r[1]));;
  s := SizesConjugacyClasses(t);;
  N := Size(t);;
  if not (p[1]=a[3] and ForAll(p,x -> IsInt(x) and x >= 0)
          and Sum(s)=N and Sum([1..Length(s)],i -> s[i]*p[i])=N
          and Sum([1..Length(s)],i -> s[i]*p[i]^2)=3*N) then
    Error("rank-three character check failed");
  fi;
  z := Filtered([1..Length(s)],i -> p[i]=0);;
  D := Sum(s{z});;
  Print(a[1]," zeros=",ClassNames(t){z},"\nD=",D," order=",N,
        " delta=",D/N," margin=",325*D-89*N,"\n");
od;
QUIT;
'''
    result = run([gap, "-q", "-b"], input=program, text=True,
                 capture_output=True, timeout=180)
    print(result.stdout, result.stderr)
else:
    print("GAP not on PATH")
    print("Python backends:", {m: find_spec(m) is not None
                               for m in ("sage", "libgap", "gappy", "juliacall")})
    roots = [Path(p) for p in ("/usr/share/gap", "/usr/local/share/gap",
                               "/opt/gap", "/opt/homebrew/share/gap",
                               "/usr/share/sagemath", "/var/cache/apt/archives")]
    for root in roots:
        if root.is_dir():
            print(root, [str(p) for pat in ("*gap*.deb", "pkg/ctbllib*", "bin/gap*")
                         for p in root.glob(pat)])
    print("Local table candidates:", [str(p) for p in Path(".").glob("**/*")
          if any(k in p.name.lower() for k in ("ctbllib", "fi22", "fi23", "fi24", "ctofisc"))][:50])
```
