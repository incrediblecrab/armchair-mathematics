```python
from fractions import Fraction
from importlib.util import find_spec
from pathlib import Path
import shutil
import subprocess
import sys

N = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
degrees = (98280, 8386560, 8292375)
assert sum(degrees) == 2**24 - 1
assert N // degrees[2] == 2**11 * 244823040
assert all(N % n == 0 and (N // n) % 13 != 0 for n in degrees)
print("Co1 order:", N, "stabilizer orders:", [N // n for n in degrees])

gap_code = r'''
SizeScreen([4096,24]);;
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  (function()
    local t, names, n, candidates, h, id, f, z, sizes, d, pi, i, j;
    t := CharacterTable("Co1");
    names := ClassNames(t);
    sizes := SizesConjugacyClasses(t);
    Print("Parent classes: ", Length(names), "; group order: ", Size(t), "\n");
    candidates := ["Co2","Co3","2^11:M24"];
    if HasMaxes(t) then Append(candidates, Maxes(t)); fi;
    for n in [98280,8386560,8292375] do
      for id in Set(candidates) do
        h := CharacterTable(id);
        if h = fail or Size(t) <> n*Size(h) then continue; fi;
        f := GetFusionMap(h,t);
        if f = fail then
          Print("No stored fusion for ", Identifier(h), "\n");
          continue;
        fi;
        pi := List(names, x -> 0);
        for i in [1..Length(f)] do
          j := f[i];
          pi[j] := pi[j] + SizesCentralizers(t)[j]/SizesCentralizers(h)[i];
        od;
        if pi[1] <> n or not ForAll(pi,IsInt) or pi*sizes <> Size(t) then
          Error("invalid fixed-point counts");
        fi;
        z := Filtered([1..Length(names)], i -> pi[i]=0);
        if z <> Difference([1..Length(names)],Set(f)) then Error("fusion mismatch"); fi;
        d := Sum(sizes{z});
        Print("H=",Identifier(h)," degree=",n," Z=",List(names{z},UppercaseString),
              "\nD=",d," delta=",d/Size(t)," margin=",325*d-89*Size(t),"\n");
        break;
      od;
    od;
  end)();
fi;
QUIT;
'''
gap = shutil.which("gap") or shutil.which("gap.sh")
if gap:
    run = subprocess.run([gap, "-q", "-b"], input=gap_code, text=True,
                         capture_output=True, timeout=220)
    print(run.stdout, run.stderr, "exit:", run.returncode)
else:
    print("GAP not on PATH. Local mathematical software:",
          {m: find_spec(m) is not None
           for m in ("sage", "libgap", "gappy", "mmgroup", "cypari2", "pynauty")})
    roots = [Path(p) for p in ("/usr/share/gap", "/usr/local/share/gap",
                               "/opt/gap", "/opt/homebrew/share/gap")]
    roots += [Path(sys.prefix) / "share/gap", Path.cwd()]
    for root in dict.fromkeys(roots):
        if root.is_dir():
            for pattern in ("pkg/ctbllib*", "pkg/CTblLib*", "ctbllib*",
                            "gap*/pkg/ctbllib*", "cto*.tbl*", "Co1*", "co1*"):
                for p in sorted(root.glob(pattern)):
                    print("Local table candidate:", p)

    # Every 13-singular element deranges in all three actions. For P of
    # order 13, C(P) splits as P times a 13'-group, and [N(P):C(P)] <= 12.
    # Each such element centralizes its unique order-13 subgroup.
    floor = Fraction(12, 13 * 12)
    print("Common certified partial mass >=", floor,
          "; D >=", int(N * floor), "(not the full derangement count)")
```
