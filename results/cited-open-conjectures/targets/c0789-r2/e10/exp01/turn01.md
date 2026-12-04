```python
from collections import Counter
from itertools import combinations
from math import comb, lcm
import shutil, subprocess

# A nonidentity h fixing f finite vertices fixes f(f-1) oriented factors:
# one for each ordered pair of fixed neighbors of infinity. The unique
# agreement of any two noninverse such factors is h-fixed. At a moved
# vertex their images are therefore all distinct, moved, and not that
# vertex. Inverse factors never agree. Hence f(f-1) <= 14-f.
def partitions(n, lo=1):
    if not n:
        yield ()
    for i in range(lo, n + 1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

def survives(t):
    o = lcm(*t)
    return all((f := sum(c for c in t if i % c == 0))**2 <= 14
               for i in range(1, o))

types = [t for t in partitions(15) if t != (1,)*15 and survives(t)]
print("Cycle types surviving the fixed-factor bound on every nonidentity power:")
for t in types:
    print(lcm(*t), dict(sorted(Counter(t).items())))

gap = shutil.which("gap")
print("GAP available:", bool(gap), flush=True)
if gap:
    src = r'''
if not IsBoundGlobal("NrTransitiveGroups") then QUIT; fi;
n:=NrTransitiveGroups(15);;
X:=Combinations([1..15],2);;
d:=H->1+Length(Orbits(H,[1..15]))+Length(Orbits(H,X,OnSets));;
for i in [1..n] do
  G:=TransitiveGroup(15,i);;
  if Size(G)<=105 then continue; fi;
  D:=d(G);;
  if D mod 2=0 then
    Print(i," ",Size(G)," G-even ",D,"\n"); continue;
  fi;
  bad:=First(ConjugacyClasses(G),c->Order(Representative(c))>1 and
                      NrMovedPoints(Representative(c))<12);;
  if bad<>fail then
    Print(i," ",Size(G)," fixed-bound ",CycleLengths(Representative(bad),[1..15]),"\n");
    continue;
  fi;
  bad:=First(ConjugacyClassesSubgroups(G),c->d(Representative(c)) mod 2=0);;
  if bad<>fail then
    H:=Representative(bad);;
    Print(i," ",Size(G)," H-even ",Size(H)," ",d(H),"\n");
  else
    Print(i," ",Size(G)," SURVIVOR d=",D," generators=",GeneratorsOfGroup(G),"\n");
  fi;
od;
QUIT;
'''
    try:
        r = subprocess.run([gap, "-q", "-b"], input=src, text=True,
                           capture_output=True, timeout=220)
        print(r.stdout, r.stderr, sep="\n")
    except subprocess.TimeoutExpired as e:
        print("GAP partial output:", e.stdout)
```
