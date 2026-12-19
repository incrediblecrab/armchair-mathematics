```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import subprocess
import sys

G = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
# Coefficients of q^2 and q^3 in the Leech theta series E4^3 - 720*Delta.
shell4 = 3*2160 + 3*240**2 + 720*24
shell6 = 3*6720 + 6*240*2160 + 240**3 - 720*252
for norm, shell, H in [(4, shell4, 42305421312000), (6, shell6, 495766656000)]:
    degree, rem = divmod(G, H)
    assert rem == 0 and 2*degree == shell
    print(f"norm={norm} |Co1|={G} |H|={H} degree={degree}", flush=True)

gap_code = r'''
if LoadPackage("ctbllib") = fail then Error("CTblLib not available"); fi;
t := CharacterTable("Co1");;
check := function(id, degree)
    local h, f, sz, hc, gc, pi, j, k, miss, d;
    h := CharacterTable(id);
    f := GetFusionMap(h,t);
    if f = fail then Error("no stored fusion for ",id); fi;
    hc := SizesCentralizers(h);
    gc := SizesCentralizers(t);
    sz := SizesConjugacyClasses(t);
    if Length(f) <> Length(hc) or not ForAll(f,IsInt) then
        Error("incomplete fusion for ",id);
    fi;
    pi := List(gc,x->0);
    for j in [1..Length(f)] do
        k := f[j];
        pi[k] := pi[k] + gc[k]/hc[j];
    od;
    if pi[1] <> degree or not ForAll(pi,IsInt) or Sum(pi*sz) <> Size(t) then
        Error("induced trivial character failed checks for ",id);
    fi;
    miss := Difference([1..Length(gc)],Set(f));
    if miss <> Filtered([1..Length(gc)],k->pi[k]=0) then Error("support mismatch"); fi;
    d := Sum(sz{miss});
    Print(id," degree=",pi[1]," missed=",ClassNames(t){miss},"\n");
    Print("centralizers=",gc{miss},"\n");
    Print("D=",d," delta=",d/Size(t)," 325D-89|Co1|=",325*d-89*Size(t),"\n");
end;;
check("Co2",98280);
check("Co3",8386560);
Print("BOTH_FUSIONS_COMPLETE\n");
QUIT;
'''.replace("Sum(pi*sz)", "(pi*sz)")

cmd = ([which("gap")] if which("gap") else
       [which("sage"), "-gap"] if which("sage") else None)
done = False
if cmd:
    p = subprocess.run(cmd + ["-q", "-b", "-T"], input=gap_code, text=True,
                       capture_output=True, timeout=150)
    print(p.stdout, p.stderr, sep="\n")
    done = p.returncode == 0 and "BOTH_FUSIONS_COMPLETE" in p.stdout and not p.stderr.strip()

if not done:
    roots = [Path.cwd()]
    for base in map(Path, (sys.prefix, "/usr", "/usr/local", "/opt/homebrew")):
        roots.extend((base / "share/gap/pkg").glob("[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*"))
        roots.extend((base / "lib/gap/pkg").glob("[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*"))
    files = sorted({str(p) for root in roots for p in root.rglob("cto*.tbl*")})
    print("CTblLib ordinary table files:", len(files), files[:4])
    print("Local math modules:", [m for m in ("sage","libgap","mmgroup","cypari2","fpylll","pynauty")
                                  if find_spec(m) is not None])
```
