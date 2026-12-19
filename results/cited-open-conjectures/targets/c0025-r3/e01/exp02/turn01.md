```python
from fractions import Fraction
from math import prod
from pathlib import Path
from importlib.util import find_spec
import shutil, subprocess, sys

gap = shutil.which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = fail then Error("no CTblLib"); fi;
for pair in [["M11","L2(11)"],["M12","M11"],["M12","L2(11)"],
             ["M24","M23"],["HS","M22"],["McL","M22"],["Co2","M23"],["Co3","M23"]] do
  g:=CharacterTable(pair[1]);; h0:=CharacterTable(pair[2]);;
  ids:=Filtered(Set(Maxes(g)), s->Size(CharacterTable(s))=Size(h0));;
  for id in ids do
    h:=CharacterTable(id);; f:=GetFusionMap(h,g);;
    if f=fail then Print(pair," NO STORED FUSION for ",id,"\n"); continue; fi;
    labs:=ClassNames(g);; lens:=SizesConjugacyClasses(g);;
    omit:=Difference([1..Length(lens)],Set(f));;
    d:=Sum(lens{omit});;
    Print(pair," source=",id," fusion=",f," omitted=",
          List(omit,i->[labs[i],lens[i]])," D=",d," |G|=",Size(g),
          " delta=",d/Size(g)," margin=",325*d-89*Size(g),"\n");
  od;
od;
QUIT;
'''
    p = subprocess.run([gap, "-q", "-b", "-T", "-x", "4096"], input=script,
                       text=True, capture_output=True, timeout=120)
    print(p.stdout, p.stderr)

# Independently use ATLAS class centralizers and the number of fixed letters
# in the natural Mathieu representation. A class meets the actual point
# stabilizer iff its number of fixed letters is positive.
def natural(name, order, labels, centralizers, fixed):
    labels = labels.split()
    assert len(labels) == len(centralizers) == len(fixed)
    assert all(order % c == 0 for c in centralizers)
    sizes = dict(zip(labels, (order // c for c in centralizers)))
    assert sum(sizes.values()) == order
    for k in range(1, 6):  # both natural actions are 5-transitive
        assert sum(sizes[l] * prod(f-j for j in range(k))
                   for l, f in zip(labels, fixed)) == order
    def certify(action, omit):
        omitted = [(l, sizes[l]) for l in labels if l in omit]
        D = sum(n for l, n in omitted)
        print(action, "omitted", omitted, "D", D, "|G|", order,
              "delta", Fraction(D, order), "325D-89|G|", 325*D-89*order)
    certify(name, {l for l, f in zip(labels, fixed) if not f})
    return certify

m12 = natural("M12/M11", 95040,
    "1A 2A 2B 3A 3B 4A 4B 5A 6A 6B 8A 8B 10A 11A 11B",
    [95040,240,192,54,36,32,32,10,12,6,8,8,10,11,11],
    [12,0,4,3,0,0,4,2,0,1,0,2,0,1,1])
# The maximal L2(11) is transitive on the 12 letters (otherwise it is
# inside an M11). Its action is the projective line: orders 2,3,6 are
# nonsplit and fix no letter, order 5 is split, and order 11 fixes one.
# Both 11-classes occur as powers since the ambient centralizer has order 11
# and the two ambient 11-classes comprise generators of conjugate Sylows.
m12("M12/maximal L2(11)", set("2B 3A 4A 4B 6B 8A 8B 10A".split()))
natural("M24/M23", 244823040,
    "1A 2A 2B 3A 3B 4A 4B 4C 5A 6A 6B 7A 7B 8A 10A 11A 12A 12B "
    "14A 14B 15A 15B 21A 21B 23A 23B",
    [244823040,21504,7680,1080,504,384,128,96,60,24,24,42,42,16,20,11,
     12,12,14,14,15,15,21,21,23,23],
    [24,8,0,6,0,0,4,0,4,2,0,3,3,2,0,2,0,0,1,1,1,1,0,0,1,1])

print("offline backends:", {s: bool(find_spec(s)) for s in
      ("sage", "libgap", "gappy", "mmgroup")}, "GAP:", bool(gap))
for root in (Path.cwd(), Path(sys.prefix)/"share/gap/pkg",
             Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg")):
    if root.is_dir():
        print("local table resources:", [p.name for p in root.iterdir()
              if any(w in p.name.lower() for w in ("atlas","ctbl","gap","sporadic"))])
```
