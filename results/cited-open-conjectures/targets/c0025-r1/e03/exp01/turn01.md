```python
import shutil
import subprocess
from importlib.util import find_spec

gap = shutil.which("gap")
if gap is None:
    print("GAP not on PATH")
    print("sage:", shutil.which("sage"), "C++:", shutil.which("c++"))
    print("Python modules:", {m: find_spec(m) is not None
                              for m in ("sage", "libgap", "numba", "galois")})
else:
    program = r'''
SizeScreen([240,40]);;
nn := 17971200;;
if LoadPackage("primgrp") <> fail then
  for dd in [1600,2304] do
    gs := AllPrimitiveGroups(NrMovedPoints, dd, Size, nn, IsSimpleGroup, true);
    Print("degree=", dd, " matching groups=", Length(gs), "\n");
    for gg in gs do
      hh := Stabilizer(gg,1);
      if Size(hh)*dd <> nn then Error("incorrect stabilizer index"); fi;
      hist := ListWithIdenticalEntries(dd,0);
      for elt in hh do
        ff := dd-NrMovedPoints(elt);
        hist[ff] := hist[ff]+1;
      od;
      used := Filtered([1..dd], i -> hist[i]>0);
      if Sum(hist) <> Size(hh) or hist[dd] <> 1 then
        Error("incomplete stabilizer histogram");
      fi;
      der := nn-dd*Sum(used,i -> hist[i]/i);
      if not IsInt(der) then Error("nonintegral incidence count"); fi;
      Print("G=", IsomorphismTypeInfoFiniteSimpleGroup(gg).name,
            " primitive ID=", PrimitiveIdentification(gg),
            " |H|=",Size(hh),"\n");
      Print("[fixed cosets, stabilizer elements]=",List(used,i->[i,hist[i]]),"\n");
      Print("D=",der," delta=",der/nn," D-threshold=",der-4921344,"\n");
    od;
  od;
else
  Print("Primitive Groups Library unavailable\n");
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b", "-T"], input=program,
                            text=True, capture_output=True, timeout=275)
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr, end="")
```
