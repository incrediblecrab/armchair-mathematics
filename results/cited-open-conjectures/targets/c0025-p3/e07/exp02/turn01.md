```python
from collections import Counter
from fractions import Fraction
from importlib.util import find_spec
from math import factorial, lcm, prod
from pathlib import Path
import shutil
import subprocess
import sys

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

counts = Counter()
for t in partitions(12):
    if (12 - len(t)) % 2 == 0:
        z = prod(k**m * factorial(m) for k, m in Counter(t).items())
        counts[lcm(*t)] += factorial(12) // z
h = factorial(12) // 2
g = 2**14 * 3**6 * 5**6 * 7 * 11 * 19
assert sum(counts.values()) == h and g == 1140000 * h
print("A12 orders:", sorted(counts))
print("|HN|:", g, "least D excluding action:", (89*g + 324)//325)

gap = shutil.which("gap")
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then Error("no CTblLib"); fi;
t := CharacterTable("HN");; u := CharacterTable("A12");;
s := SizesConjugacyClasses(t);; o := OrdersClassRepresentatives(t);;
a := Set(OrdersClassRepresentatives(u));; n := Size(t);;
if n <> 1140000 * Size(u) then Error("wrong tables"); fi;
ids := [1..Length(s)];; names := ClassNames(t);;
screen := Filtered(ids,i->not o[i] in a);;
ds := Sum(s{screen});;
Print("order screen (name,size): ",List(screen,i->[names[i],s[i]]),"\n",
      "D_screen = ",ds,", fraction = ",ds/n,", margin = ",325*ds-89*n,"\n");
f := GetFusionMap(u,t);;
if f = fail then Print("No stored direct fusion\n"); else
  hit := Set(f);; miss := Difference(ids,hit);; d := Sum(s{miss});;
  if List(f,i->o[i]) <> OrdersClassRepresentatives(u) then Error("fusion orders"); fi;
  Print("fusion image: ",hit,"\nmissed (name,size): ",List(miss,i->[names[i],s[i]]),
        "\nD = ",d,", delta = ",d/n,", margin = ",325*d-89*n,"\n");
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b"], input=program, text=True,
                            capture_output=True, timeout=160)
    print(result.stdout, result.stderr)
else:
    print("GAP not on PATH. Local alternatives:",
          {m: bool(find_spec(m)) for m in ("sage", "libgap", "gappy", "mmgroup")})
    roots = {Path.cwd(), Path(sys.prefix) / "share", Path("/usr/share"),
             Path("/usr/local/share"), Path("/opt/homebrew/share")}
    patterns = ("ctbllib*", "gap*", "sage*/gap*", "GAP*", "tbl/ctospora*",
                "ctospora*", "ctoalter*", "*HN*.json", "*HN*.tbl")
    print("Local table/package matches:",
          sorted({str(p) for root in roots for pat in patterns for p in root.glob(pat)}))
```
