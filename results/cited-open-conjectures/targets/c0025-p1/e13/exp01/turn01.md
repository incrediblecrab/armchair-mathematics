```python
from collections import deque
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import shutil
import subprocess
import numpy as np
from sympy import Matrix

Horder = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
Gorder = 2**36 * prod(2**d - (-1)**d for d in (2, 5, 6, 8, 9, 12)) // 3
assert Gorder % Horder == 0 and gcd(Horder, 11 * 19) == 1
print("G/H degree:", Gorder // Horder)

# Independent check: enumerate W(E6), then average the 11/19-singular
# proportions of the twisted tori. The central quotient has order 3.
I = np.eye(6, dtype=np.int16)
cartan = 2 * I
for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]:
    cartan[i, j] = cartan[j, i] = -1
gens = []
for i in range(6):
    s = I.copy()
    s[i] -= cartan[i]
    gens.append(s)

def matrix(key):
    return np.frombuffer(key, dtype=np.int16).reshape(6, 6)

identity = I.tobytes()
remaining = {identity}
queue = deque([identity])
while queue:
    w = matrix(queue.popleft())
    for s in gens:
        key = (s @ w).tobytes()
        if key not in remaining:
            remaining.add(key)
            queue.append(key)
Worder = len(remaining)
assert Worder == 51840

subtotal = Fraction()
rows = []
number_of_classes = 0
while remaining:
    rep = remaining.pop()
    queue = deque([rep])
    size = 0
    while queue:
        w = matrix(queue.popleft())
        size += 1
        for s in gens:
            key = (s @ w @ s).tobytes()
            if key in remaining:
                remaining.remove(key)
                queue.append(key)
    number_of_classes += 1
    t = abs(int(Matrix((2 * I + matrix(rep)).tolist()).det()))
    primary_part = 1
    for p in (11, 19):
        n = t
        while n % p == 0:
            primary_part *= p
            n //= p
    if primary_part > 1:
        mass = Fraction(size, Worder) * (1 - Fraction(1, primary_part))
        rows.append((t, Worder // size, str(mass)))
        subtotal += mass
assert number_of_classes == 25
print("(|T_sc|, |C_W|, contribution):", sorted(rows))
print("11-or-19 subtotal:", subtotal, "gap above 89/325:", subtotal - Fraction(89, 325), flush=True)

gap = shutil.which("gap")
sage = shutil.which("sage")
cmd = [gap] if gap else ([sage, "-gap"] if sage else None)
if cmd:
    script = r'''
(function()
local h,g,c,o,n,hs,f,fs,miss,sets,vals,pr,j,i,m,fix;
if LoadPackage("ctbllib") = fail then Print("CTblLib unavailable\n"); return; fi;
h:=CharacterTable("F4(2)");; g:=CharacterTable("2E6(2)");;
if h=fail or g=fail then Print("One or both library tables unavailable\n"); return; fi;
Print("Tables: ",Identifier(h)," -> ",Identifier(g),"; degree ",Size(g)/Size(h),"\n");
c:=SizesCentralizers(g); o:=OrdersClassRepresentatives(g); n:=ClassNames(g);
hs:=SizesConjugacyClasses(h);
pr:=Filtered([1..Length(c)],i->o[i] mod 11=0 or o[i] mod 19=0);
Print("Prime check (label, centralizer): ",List(pr,i->[n[i],c[i]]),
      "; subtotal ",Sum(pr,i->1/c[i]),"\n");
f:=GetFusionMap(h,g);
if f=fail then
  Print("No stored fusion; computing all admissible maps\n");
  fs:=PossibleClassFusions(h,g);
else
  Print("Using stored fusion\n");
  fs:=[f];
fi;
if fs=fail or Length(fs)=0 then Print("No fusion certificate\n"); return; fi;
miss:=f->Difference([1..Length(c)],Set(f));
sets:=Set(fs,miss);
vals:=Set(sets,m->Sum(m,i->1/c[i]));
Print("Maps: ",Length(fs),"; distinct complements: ",Length(sets),
      "; distinct deltas: ",vals,"\n");
if Length(vals)<>1 then Print("Embedding unresolved; no exact delta claimed\n"); return; fi;
f:=fs[1]; m:=miss(f);
if not ForAll(pr,i->i in m) then Error("prime-order cross-check failed"); fi;
fix:=List(c,i->0);
for j in [1..Length(f)] do fix[f[j]]:=fix[f[j]]+hs[j]*c[f[j]]/Size(h); od;
if not ForAll(fix,IsInt) or fix[1]<>Size(g)/Size(h)
   or Sum([1..Length(c)],i->fix[i]/c[i])<>1
   or m<>Filtered([1..Length(c)],i->fix[i]=0) then Error("coset character check failed"); fi;
Print("Missing classes for displayed fusion (label, G-centralizer):\n");
for i in m do Print(n[i]," ",c[i],"\n"); od;
Print("delta=",vals[1],"; additional mass beyond primes=",vals[1]-Sum(pr,i->1/c[i]),
      "; gap=",vals[1]-89/325,"\n");
end)();
QUIT;
'''
    try:
        r = subprocess.run(cmd + ["-q", "-b"], input=script, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=220)
        print(r.stdout, "GAP exit:", r.returncode)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(errors="replace"), "GAP fusion computation timed out")
else:
    print("No GAP executable; checking for standalone CTblLib data")
    roots = [Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/homebrew/share/gap"), Path("/usr/share/gap-ctbllib")]
    for root in roots:
        for pattern in ("ctprimar.tbl*", "*/ctprimar.tbl*", "ctbllib*/*/ctprimar.tbl*",
                        "pkg/[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*/*/ctprimar.tbl*"):
            for path in root.glob(pattern):
                print("CTblLib index:", path)
```
